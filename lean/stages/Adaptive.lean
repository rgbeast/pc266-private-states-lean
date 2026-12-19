import stages.Refine
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

-- Operational semantics of a finite-depth protocol. M is an arbitrary input
-- matrix. K and H are accumulated local amplitudes on the current path.
inductive Adaptive [Fintype I] (a : I → A) (b : I → B) (m p q : ℕ) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
      ℕ → Op A X → Op B Y → (Loc I → Loc (ShieldOut m p q)) → Prop
  | done {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op A X} {H : Op B Y} {n : ℕ} (U : Final X m p) (V : Final Y m q)
      (hu : gram U = identLoc) (hv : gram V = identLoc) :
      Adaptive a b m p q n K H (singleCP (localLeaf a b (chain K U) (chain H V)))
  | step {X Y D E Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
      [Countable Z] [Nonempty Z] {n : ℕ} {K : Op A X} {H : Op B Y}
      {l r : Z → ℕ} (U : ∀ z, Fin (l z + 1) → Op X D)
      (V : ∀ z, Fin (r z + 1) → Op Y E) (ok : LocalRound U V)
      (W : ∀ z, Fin (l z + 1) → Fin (r z + 1) → Loc I → Loc (ShieldOut m p q))
      {C : Loc I → Loc (ShieldOut m p q)}
      (series : ∀ M, HasSum (fun z => ∑ i, ∑ j, W z i j M) (C M))
      (next : ∀ z i j, Adaptive a b m p q n (chain K (U z i)) (chain H (V z j)) (W z i j)) :
      Adaptive a b m p q (n+1) K H C

variable [Fintype I] [DecidableEq I] {a : I → A} {b : I → B}
  {C : Loc I → Loc (ShieldOut m p q)}

theorem realize_adaptive [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op A X} {H : Op B Y} {n : ℕ}
    (h : Adaptive a b m p q n K H C) :
    ∃ G : Table I (ShieldOut m p q), Realized a b K H G ∧ act G = C := by
  induction h with
  | @done X Y _ _ _ _ K H _ U V hu hv =>
    exact ⟨_,compile_discrete (Discrete.done (n := 0) U V hu hv),rfl⟩
  | @step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U V ok W C0 series _ ih =>
    choose F g e using ih
    let group := fun z => ∑ i, ∑ j, F z i j
    have t : ∀ M, HasSum (fun z => act (group z) M) (C0 M) := by
      intro M
      simp only [group,table_sum,e]
      exact series M
    obtain ⟨G,u,w⟩ := table_of_series t
    exact ⟨G,refine_round U V ok F u g,w⟩

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def FiniteRounds (a : I → A) (b : I → B) (m p q : ℕ)
    (C : Loc I → Loc (ShieldOut m p q)) :=
  ∃ n, Adaptive a b m p q n (wire _) (wire _) C

theorem finite_rounds_compile (h : FiniteRounds a b m p q C) :
    ∃ (r : ℕ) (L : Fin r → Final A m p) (R : Fin r → Final B m q),
       Fine L R (wire _) (wire _) univ ∧ C = keepMap a b L R := by
  obtain ⟨_,w⟩ := h
  obtain ⟨G,⟨r,L,R,run,v⟩,g⟩ := realize_adaptive w
  refine ⟨r,L,R,run,?_⟩
  rw [← g,← v]
  funext M
  rw [table_sum]
  rfl

theorem finite_rounds_fine (h : FiniteRounds a b m p q C) :
    FineChannel a b m (sizePair p q) C := by
  obtain ⟨r,L,R,w,g⟩ := finite_rounds_compile h
  exact ⟨r,p,q,0,0,L,R,w,.inl ⟨rfl,g⟩⟩

end Lockability.Instrument.Privacy

