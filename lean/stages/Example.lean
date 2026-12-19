import stages.Records
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

-- Repeated fair-coin stopping weights. Each outcome is strictly positive.
def tailWeight (n : ℕ) : ℝ := 1 / 2 / 2 ^ n

theorem tail_positive (n : ℕ) : 0 < tailWeight n := by
  unfold tailWeight
  positivity

theorem random_prefix [Fintype I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (a : I → A) (b : I → B) (K : Op A X) (H : Op B Y)
    (U : Final X m p) (V : Final Y m q) (hu : gram U = identLoc) (hv : gram V = identLoc) :
    Adaptive a b m p q 1 K H (singleCP (localLeaf a b (chain K U) (chain H V))) := by
  let c := fun n => Real.sqrt (tailWeight n)
  let L := fun (n : ℕ) (_ : Fin 1) => c n • wire X
  let R := fun (_ : ℕ) (_ : Fin 1) => wire Y
  let T := localLeaf a b (chain K U) (chain H V)
  let W := fun (n : ℕ) (_ _ : Fin 1) => act (tailWeight n • outerTable T)
  have weights : HasSum tailWeight 1 := hasSum_geometric_two' 1
  have sq (n : ℕ) : c n ^ 2 = tailWeight n := Real.sq_sqrt (tail_positive n).le
  refine Adaptive.step (l := fun _ => 0) (r := fun _ => 0) L R (.inl ⟨?_,?_⟩) W ?_ ?_
  · simpa only [sum_const,card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul,L,scale_gram,sq,wire_gram,one_smul] using
      (show HasSum (fun n => tailWeight n • (identLoc (A := X))) identLoc by
        simpa only [one_smul] using weights.smul_const (identLoc (A := X)))
  · intro z
    simp only [R,sum_const,card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul,wire_gram]
  · intro M
    have g : HasSum (fun n => tailWeight n • outerTable T) (outerTable T) := by
      simpa only [one_smul] using weights.smul_const (outerTable T)
    simp only [W,sum_const,card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul]
    exact table_series g M
  · intro n i j
    have e := leaf_scale a b (chain K U) (chain H V) (c n) 1
    rw [mul_one,sq,one_smul] at e
    dsimp only [L,R,W,T]
    rw [chain_scale,pass_wire,pass_wire,← e,table_single,← scale_chain]
    exact .done U V hu hv

end Lockability.Instrument.Privacy

