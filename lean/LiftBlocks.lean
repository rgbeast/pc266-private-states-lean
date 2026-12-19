import Align
noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {e r m p q : ℕ}
abbrev Room (p q e : ℕ) := (Fin p ⊕ Fin e) × (Fin q ⊕ Unit)
abbrev Block (p q e : ℕ) := Matrix (Fin e) (Room p q e) ℂ

def pad (W : Output r m p q e) (o : Outcomes r m) : Block p q e :=
  fun a z => Sum.elim (fun i => Sum.elim (fun j => W.F o i j a) (fun _ => 0) z.2) (fun _ => 0) z.1

def aux (p q : ℕ) (D : Sq e) : Block p q e :=
  fun a z => Sum.elim (fun _ => 0) (fun b => Sum.elim (fun _ => 0) (fun _ => D a b) z.2) z.1

theorem pad_eve (W : Output r m p q e) (o : Outcomes r m) :
    pad W o * (pad W o)ᴴ = (eve W o : Sq e) := by
  ext i j
  simp [Matrix.mul_apply,Room,Fintype.sum_sum_type,Fintype.sum_prod_type,pad,eve,Complex.star_def]

theorem aux_sq (p q : ℕ) (D : Sq e) :
    aux p q D * (aux p q D)ᴴ = D*Dᴴ := by
  ext i j
  simp [Matrix.mul_apply,Room,Fintype.sum_sum_type,Fintype.sum_prod_type,aux]

theorem aux_dist (p q : ℕ) (D E : Sq e) :
    energy (aux p q D - aux p q E) = energy (D-E) := by
  simp [energy,Room,Fintype.sum_sum_type,Fintype.sum_prod_type,aux,norm2]

theorem ideal_pos (V : Fin r → Loc (Fin e)) (v : ∀ t, positiveOp (V t)) (o : Outcomes r m) :
    positiveOp (idealEve V o) := by
  by_cases h : o.2.1 = o.2.2
  · obtain ⟨d,M,H⟩ := v o.1
    let x := (m:ℝ)⁻¹
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    refine ⟨d,fun i j => (Real.sqrt x : ℂ) * M i j,?_⟩
    funext i j
    simp only [idealEve,h,if_true,H,gram,mul_sum,_root_.map_mul,Complex.conj_ofReal,
      div_eq_inv_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_mul_mul_comm (Real.sqrt x : ℂ) _ (Real.sqrt x : ℂ),← Complex.ofReal_mul,
      Real.mul_self_sqrt hx]
    simp [x]
  · exact ⟨0,fun _ _ => 0,by funext i j; simp [idealEve,h,gram]⟩

open Classical in
def root (X : Loc (Fin e)) : Sq e := if h : positiveOp X then (pos_matrix h).sqrt else 0

theorem root_zero : root (0 : Loc (Fin e)) = 0 := by
  unfold root
  split
  · rename_i h
    apply (pos_matrix h).posSemidef_sqrt.eq_of_sq_eq_sq PosSemidef.zero
    rw [(pos_matrix h).sq_sqrt,pow_two,zero_mul]
  · rfl

def target (p q : ℕ) (V : Fin r → Loc (Fin e)) (o : Outcomes r m) :=
  aux p q (root (idealEve V o))

theorem target_sq (V : Fin r → Loc (Fin e)) (v : ∀ t, positiveOp (V t))
    (o : Outcomes r m) : target p q V o * (target p q V o)ᴴ = (idealEve V o : Sq e) := by
  have h := ideal_pos V v o
  rw [target,aux_sq,root,dif_pos h,(pos_matrix h).posSemidef_sqrt.1.eq,
    (pos_matrix h).sqrt_mul_self]

theorem lift_one (W : Output r m p q e) (V : Fin r → Loc (Fin e))
    (v : ∀ t, positiveOp (V t)) (o : Outcomes r m)
    {H G : Loc (Fin e)} (h : positiveOp H) (g : positiveOp G)
    (E : eve W o - idealEve V o = H-G) :
    ∃ (U : Matrix (Room p q e) (Room p q e) ℂ) (B : Block p q e),
      U*Uᴴ = 1 ∧ B*U = target p q V o ∧
      energy (pad W o - B) ≤ traceR H + traceR G := by
  have a : positiveOp (eve W o) := by
    let K : Op (Fin e) (Room p q e) := fun i j => (starRingEnd ℂ) (pad W o i j)
    have b : eve W o = gram K := by
      funext i j
      have t := congrArg (fun X : Sq e => X i j) (pad_eve W o)
      simpa [gram,K,Matrix.mul_apply,Complex.star_def] using t.symm
    rw [b]
    exact gram_positive K
  let D := (pos_matrix a).sqrt
  have b : pad W o * (pad W o)ᴴ = aux p q D * (aux p q D)ᴴ := by
    rw [pad_eve,aux_sq]
    dsimp only [D]
    rw [(pos_matrix a).posSemidef_sqrt.1.eq,(pos_matrix a).sqrt_mul_self]
  obtain ⟨U,hu,u⟩ := align _ _ b
  let B := target p q V o * Uᴴ
  have t : B*U = target p q V o := by
    dsimp only [B]
    rw [Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hu,Matrix.mul_one]
  refine ⟨U,B,hu,t,?_⟩
  rw [← energy_mul _ U hu,Matrix.sub_mul,u,t,target,aux_dist,root,dif_pos (ideal_pos V v o)]
  exact roots_close a (ideal_pos V v o) h g E

end Lockability.Instrument.Privacy
