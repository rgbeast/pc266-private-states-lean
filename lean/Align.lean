import Roots
noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
abbrev Vec (J : Type) := EuclideanSpace ℂ J
def vec (a : J → ℂ) : Vec J := (WithLp.equiv 2 _).symm a
def spanMap (A : Matrix I J ℂ) : (I → ℂ) →ₗ[ℂ] Vec J where
  toFun z := ∑ i, z i • vec (A i)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' x y := by simp [Finset.smul_sum,MulAction.mul_smul]

omit [Fintype I] [DecidableEq J] in
theorem row_inner (A : Matrix I J ℂ) (i j : I) :
    inner (vec (A i)) (vec (A j)) = (A*Aᴴ) j i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,vec,dotProduct,Matrix.mul_apply,mul_comm]

omit [DecidableEq J] in
theorem span_norm (A B : Matrix I J ℂ) (h : A*Aᴴ = B*Bᴴ) (z : I → ℂ) :
    ‖spanMap A z‖ = ‖spanMap B z‖ := by
  have v : ‖spanMap A z‖ ^ 2 = ‖spanMap B z‖ ^ 2 := by
    rw [norm_sq_eq_inner (𝕜 := ℂ),norm_sq_eq_inner (𝕜 := ℂ)]
    change RCLike.re (inner (∑ i, z i • vec (A i)) (∑ i, z i • vec (A i))) =
      RCLike.re (inner (∑ i, z i • vec (B i)) (∑ i, z i • vec (B i)))
    simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,row_inner,h]
  nlinarith [norm_nonneg (spanMap A z),norm_nonneg (spanMap B z)]

omit [DecidableEq J] in
theorem span_iso (A B : Matrix I J ℂ) (h : A*Aᴴ = B*Bᴴ) :
    ∃ L : Vec J →ₗᵢ[ℂ] Vec J, ∀ i, L (vec (A i)) = vec (B i) := by
  classical
  let T := spanMap A
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective T.rangeRestrict
    T.range_rangeRestrict
  have inv (y : LinearMap.range T) : T (g y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hg y)
  let L : LinearMap.range T →ₗᵢ[ℂ] Vec J :=
    { toLinearMap := (spanMap B).comp g
      norm_map' := fun y => by
        change ‖spanMap B (g y)‖ = ‖y.val‖
        rw [← span_norm A B h]
        exact congrArg norm (inv y) }
  refine ⟨L.extend,fun i => ?_⟩
  let z : I → ℂ := Pi.single i 1
  have f (M : Matrix I J ℂ) : spanMap M z = vec (M i) := by
    change ∑ j, z j • vec (M j) = _
    simp [z,Pi.single_apply,ite_smul]
  rw [← f A,← f B]
  let y := T.rangeRestrict z
  change L.extend y.val = _
  rw [LinearIsometry.extend_apply]
  change spanMap B (g y) = spanMap B z
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero,← span_norm A B h]
  change ‖T (g y - z)‖ = 0
  rw [map_sub,inv]
  change ‖T z - T z‖ = 0
  simp

theorem align (A B : Matrix I J ℂ) (h : A*Aᴴ = B*Bᴴ) :
    ∃ U : Matrix J J ℂ, U*Uᴴ = 1 ∧ A*U = B := by
  obtain ⟨L,E⟩ := span_iso A B h
  let U : Matrix J J ℂ := fun i j => L (EuclideanSpace.single i 1) j
  refine ⟨U,?_,?_⟩
  · ext i j
    rw [← row_inner]
    change inner (L (EuclideanSpace.single j 1)) (L (EuclideanSpace.single i 1)) = _
    rw [L.inner_map_map]
    simp [EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,Matrix.one_apply,eq_comm]
  · ext i j
    have ex : vec (A i) = ∑ u, A i u • EuclideanSpace.single u 1 := by
      apply ext_inner_left ℂ
      intro w
      simp [inner_sum,inner_smul_right,EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_eq_star_dotProduct,vec,dotProduct,EuclideanSpace.single_apply, mul_ite, mul_comm]
    have e := E i
    rw [ex,map_sum] at e
    have c := congrArg (fun v : Vec J => (inner (EuclideanSpace.single j 1) v : ℂ)) e
    simpa [U,inner_sum,inner_smul_right,EuclideanSpace.inner_single_left,Matrix.mul_apply,vec] using c

end Lockability.Instrument.Privacy
