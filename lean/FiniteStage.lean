import LinkedRates
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {A B I : Type} {r m p q : ℕ}

-- A finite branching, fine-grained realization. The receiving laboratory
-- may apply a conditional isometry. Further Kraus outcomes can branch
-- at the next node. Only the total channel is used at the root.
inductive Fine (L : Fin r → Final A m p) (R : Fin r → Final B m q) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
      Op A X → Op B Y → Finset (Fin r) → Prop
  | finish {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op A X} {H : Op B Y} (t : Fin r) (U : Final X m p) (V : Final Y m q)
      (hu : gram U = identLoc) (hv : gram V = identLoc)
      (el : L t = chain K U) (er : R t = chain H V) : Fine L R K H {t}
  | send {X Y D E Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
      [Fintype Z] [DecidableEq Z] [Nonempty Z]
      {K : Op A X} {H : Op B Y} (U : Z → Op X D) (V : Z → Op Y E)
      (T : Z → Finset (Fin r))
      (ok : ((∑ i, gram (U i)) = identLoc ∧ ∀ i, gram (V i) = identLoc) ∨
            ((∑ i, gram (V i)) = identLoc ∧ ∀ i, gram (U i) = identLoc))
      (dis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
      (next : ∀ i, Fine L R (chain K (U i)) (chain H (V i)) (T i)) :
      Fine L R K H (univ.biUnion T)

theorem fine_run {L : Fin r → Final A m p} {R : Fin r → Final B m q}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op A X} {H : Op B Y} {S : Finset (Fin r)} (w : Fine L R K H S) :
    Run L R K H S := by
  induction w with
  | finish t U V a b c d => exact .finish t U V a b c d
  | send U V T ok dis _ ih =>
    rcases ok with ⟨a,b⟩ | ⟨a,b⟩
    · apply announce_left univ univ_nonempty U a T (fun i _ j _ => dis i j)
      intro i _
      exact flip_run (precompose (flip_run (ih i)) _ (V i) (b i) rfl)
    · apply announce_right univ univ_nonempty V a T (fun i _ j _ => dis i j)
      intro i _
      exact precompose (ih i) _ (U i) (b i) rfl

variable [Fintype I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def FineChannel (a : I → A) (b : I → B) (m d : ℕ)
    (E : Loc I → Loc (Joint m d)) :=
  ∃ (r p q s l : ℕ) (L : Fin r → Final A m p) (R : Fin r → Final B m q),
    Fine L R (wire _) (wire _) univ ∧
    ((∃ h : d = sizePair p q, h ▸ E = keepMap a b L R) ∨
     (∃ (J : Fin r → Split p q s l) (h : d = sizePair s 1),
       (∀ t, gram (J t) = identLoc) ∧ h ▸ E = splitMap a b L R J))

theorem fine_channel {a : I → A} {b : I → B} {E : Loc I → Loc (Joint m p)}
    (w : FineChannel a b m p E) : TreeChannel a b m p E := by
  obtain ⟨r,c,d,s,l,L,R,u,h⟩ := w
  rcases h with ⟨rfl,rfl⟩ | ⟨J,rfl,g,rfl⟩
  · exact .keep (fine_run u)
  · exact .discard (fine_run u) J g

theorem fine_linked {a : I → A} {b : I → B} {E : Loc I → Loc (Joint m p)}
    {e : ℕ} {P : Op I (Fin e)} (w : ByLinks P (FineChannel a b m p) E) :
    ByLinks P (TreeChannel a b m p) E := by
  obtain ⟨v,x,y,d,T,B,g,D,U,C,h,k,f,c⟩ := w
  exact ⟨v,x,y,d,T,B,g,D,U,C,fun n => fine_channel (h n),k,f,c⟩



-- One finite channel works simultaneously on every normalized test input.
-- The antecedent on positivity permits the general RecordMap interface.
theorem uniform_finite_approx {a : I → A} {b : I → B} {T : Type}
    {Z : RecordMap I (Joint m p) T}
    {link : ∀ {S T : Type}, RecordMap I (Joint m p) S → RecordMap I (Joint m p) T → Prop}
    (h : LinkedLimit (FineChannel a b m p) @link Z) {δ : ℝ} (hd : 0 < δ) :
    ∃ E, TreeChannel a b m p E ∧
      ∀ (e : ℕ) (P : Op I (Fin e)), tr (gram P) = 1 →
        positiveJoint (E (gram P)) → positiveJoint (Z.total (gram P)) →
        Near (E (gram P)) (Z.total (gram P)) δ := by
  obtain ⟨C,g,c⟩ := linked_limit h
  obtain ⟨N,H⟩ := c δ hd
  refine ⟨_,fine_channel (g N),fun _ P t u v => ?_⟩
  simpa only [t,mul_one] using stabilized_total (H N le_rfl) P u v

omit [Fintype I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem linked_private_approx {k n e : ℕ} {xs : List (Step (2*k))}
    (S : Purification xs n e) {E : Loc (Input xs n) → Loc (Joint m p)}
    (h : ByLinks S.psi (FineChannel Prod.fst Prod.snd m p) E)
    {ε δ : ℝ} (w : Pass (E (gram S.psi)) ε) (hd : 0 < δ) :
    ∃ M ∈ finiteOutputs xs n m p, Valid M ∧ Near M (E (gram S.psi)) δ ∧
      Pass M (δ+ε) := by
  have g := channel_inclusion (tree_base S) (links_inclusion (fine_linked h))
  obtain ⟨M,b,v,d⟩ := g.2 δ hd
  obtain ⟨U,N,u,l,y⟩ := w
  exact ⟨M,b,v,d,U,N,u,l,triangle d y⟩

end Lockability.Instrument.Privacy

