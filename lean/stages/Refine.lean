import stages.Compile
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

theorem pass_wire [Fintype X] [DecidableEq X] (K : Op A X) :
    chain K (wire X) = K := by
  funext i j
  simp [wire,chain,identLoc,mul_ite]

theorem sum_dependent {T : Z → Type} [Fintype Z] [∀ z, Fintype (T z)]
    {M : Type} [AddCommMonoid M] (f : (Σ z, T z) → M) :
    ∑ z, f z = ∑ i, ∑ j, f ⟨i,j⟩ := by
  rw [← univ_sigma_univ,sum_sigma]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : I → A} {b : I → B} {K : Op A X} {H : Op B Y}
  {l r' : Z → ℕ}

omit [Fintype E] [DecidableEq E] in
theorem receiveA [Fintype Z] [DecidableEq Z] [Nonempty Z] (U : Z → Op X D)
    (ok : (∑ i, gram (U i)) = identLoc) (F : Z → Table I (ShieldOut m p q))
    (h : ∀ i, Realized a b (chain K (U i)) H (F i)) :
    Realized a b K H (∑ i, F i) := by
  have g := assemble (a := a) (b := b) (K := K) (H := H) U (fun _ => wire Y)
    (fun _ => 1) (fun _ => 1) F (.inl ⟨by simpa only [one_smul] using ok,
      fun _ => by rw [one_smul,wire_gram]⟩) (fun i => by rw [pass_wire]; exact h i)
  simpa only [one_mul,one_pow,one_smul] using g

omit [Fintype D] [DecidableEq D] in
theorem receiveB [Fintype Z] [DecidableEq Z] [Nonempty Z] (V : Z → Op Y E)
    (ok : (∑ i, gram (V i)) = identLoc) (F : Z → Table I (ShieldOut m p q))
    (h : ∀ i, Realized a b K (chain H (V i)) (F i)) :
    Realized a b K H (∑ i, F i) := by
  have g := assemble (a := a) (b := b) (K := K) (H := H) (fun _ => wire X) V
    (fun _ => 1) (fun _ => 1) F (.inr ⟨by simpa only [one_smul] using ok,
      fun _ => by rw [one_smul,wire_gram]⟩) (fun i => by rw [pass_wire]; exact h i)
  simpa only [one_mul,one_pow,one_smul] using g

-- Positive list lengths permit zero maps through a single zero Kraus matrix.
def LocalRound (U : ∀ z, Fin (l z + 1) → Op X D)
    (V : ∀ z, Fin (r' z + 1) → Op Y E) :=
  (HasSum (fun z => ∑ i, gram (U z i)) identLoc ∧
    ∀ z, (∑ i, gram (V z i)) = identLoc) ∨
  (HasSum (fun z => ∑ i, gram (V z i)) identLoc ∧
    ∀ z, (∑ i, gram (U z i)) = identLoc)

theorem refine_round [Fintype I] [Nonempty Z]
    (U : ∀ z, Fin (l z + 1) → Op X D) (V : ∀ z, Fin (r' z + 1) → Op Y E)
    (ok : LocalRound U V)
    (F : ∀ z, Fin (l z + 1) → Fin (r' z + 1) → Table I (ShieldOut m p q))
    {G : Table I (ShieldOut m p q)}
    (g : HasSum (fun z => ∑ i, ∑ j, F z i j) G)
    (h : ∀ z i j, Realized a b (chain K (U z i)) (chain H (V z j)) (F z i j)) :
    Realized a b K H G := by
  classical
  rcases ok with ⟨u,v⟩|⟨v,u⟩
  · obtain ⟨s,c,n,w,e⟩ := shrink_effect u g
    letI := n.to_subtype
    let T := Σ z : s, Fin (l z + 1)
    letI : Nonempty T := ⟨⟨Classical.choice n.to_subtype,0⟩⟩
    let L := fun t : T => U t.1 t.2
    let J := fun t : T => ∑ j, F t.1 t.2 j
    rw [← e]
    have eq : (∑ t : T, ((c t.1 * 1)^2) • J t) =
        ∑ z : s, c z ^ 2 • ∑ i, ∑ j, F z i j := by
      rw [sum_dependent]
      simp only [J,mul_one,smul_sum]
    rw [← eq]
    refine assemble L (fun _ => wire Y) (fun t => c t.1) (fun _ => 1) J
      (.inl ⟨?_,fun _ => by rw [one_smul,wire_gram]⟩) ?_
    · rw [sum_dependent]
      simpa only [L,scale_gram,smul_sum] using w
    · intro t
      rw [pass_wire]
      exact receiveB (V t.1) (v _) (F t.1 t.2) (h t.1 t.2)
  · obtain ⟨s,c,n,w,e⟩ := shrink_effect v g
    letI := n.to_subtype
    let T := Σ z : s, Fin (r' z + 1)
    letI : Nonempty T := ⟨⟨Classical.choice n.to_subtype,0⟩⟩
    let R := fun t : T => V t.1 t.2
    let J := fun t : T => ∑ i, F t.1 i t.2
    rw [← e]
    have eq : (∑ t : T, ((1 * c t.1)^2) • J t) =
        ∑ z : s, c z ^ 2 • ∑ i, ∑ j, F z i j := by
      rw [sum_dependent]
      apply sum_congr rfl
      intro z _
      rw [sum_comm]
      simp only [J,one_mul,smul_sum]
    rw [← eq]
    refine assemble (fun _ => wire X) R (fun _ => 1) (fun t => c t.1) J
      (.inr ⟨?_,fun _ => by rw [one_smul,wire_gram]⟩) ?_
    · rw [sum_dependent]
      simpa only [R,scale_gram,smul_sum] using w
    · intro t
      rw [pass_wire]
      exact receiveA (U t.1) (u _) (fun i => F t.1 i t.2) (fun i => h t.1 i t.2)

end Lockability.Instrument.Privacy

