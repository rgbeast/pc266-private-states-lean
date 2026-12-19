import Mathlib.LinearAlgebra.Matrix.PosDef
import Loss
noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {e : ℕ}

theorem diag_re {A : Sq e} (h : A.PosSemidef) (i : Fin e) : 0 ≤ (A i i).re := by
  simpa [dotProduct,mulVec,Pi.single_apply] using
    h.re_dotProduct_nonneg (Pi.single i 1)

def mass (A : Sq e) := A.trace.re

theorem mass_rotate (U : Sq e) (h : U * Uᴴ = 1) (M : Sq e) :
    mass (Uᴴ * M * U) = mass M := by
  rw [mass,trace_mul_cycle,h,one_mul]
  rfl

theorem root_bound (A B H G : Sq e)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hh : H.PosSemidef) (hg : G.PosSemidef)
    (eq : A*A-B*B = H-G) :
    mass ((A-B)*(A-B)) ≤ mass H + mass G := by
  have ab : IsHermitian (A-B) := ha.1.sub hb.1
  let U : Sq e := ab.eigenvectorUnitary
  have l : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp ab.eigenvectorUnitary.2
  have r : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp ab.eigenvectorUnitary.2
  let d : Fin e → ℂ := RCLike.ofReal ∘ ab.eigenvalues
  have D : Uᴴ * (A-B) * U = Matrix.diagonal d := by
    have X : A-B = U * Matrix.diagonal d * Uᴴ := ab.spectral_theorem
    rw [X,← Matrix.mul_assoc,← Matrix.mul_assoc,l,one_mul,Matrix.mul_assoc,l,mul_one]
  have prod (M N : Sq e) :
      Uᴴ * (M*N) * U = (Uᴴ * M * U) * (Uᴴ * N * U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,r,one_mul]
  have E : Uᴴ * H * U - Uᴴ * G * U =
      Matrix.diagonal d * (Uᴴ * A * U) + (Uᴴ * B * U) * Matrix.diagonal d := by
    rw [← D,← prod,← prod,← Matrix.add_mul,← Matrix.mul_add,
        Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel,eq,Matrix.mul_sub,Matrix.sub_mul]
  rw [← mass_rotate U r ((A-B)*(A-B)),prod,D,← mass_rotate U r H,← mass_rotate U r G]
  simp only [mass,Matrix.trace,Matrix.diag_apply,Complex.re_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have v := congrArg (fun X : Sq e => (X i i).re) E
  have w := congrArg (fun X : Sq e => (X i i).re) D
  rw [Matrix.mul_sub,Matrix.sub_mul] at w
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq,Complex.sub_re,Complex.add_re,Complex.mul_re] at v w ⊢
  have iz : (d i).im = 0 := by simp [d]
  rw [iz] at v ⊢
  have a := diag_re (ha.conjTranspose_mul_mul_same U) i
  have b := diag_re (hb.conjTranspose_mul_mul_same U) i
  have x := diag_re (hh.conjTranspose_mul_mul_same U) i
  have y := diag_re (hg.conjTranspose_mul_mul_same U) i
  rcases le_total 0 (d i).re with p|p
  · nlinarith [mul_nonneg p b,congrArg (fun z => z * (d i).re) w]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg p a,congrArg (fun z => z * (d i).re) w]


variable {J : Type} [Fintype J]

def energy (A : Matrix (Fin e) J ℂ) := ∑ i, ∑ j, norm2 (A i j)

theorem energy_eq (A : Matrix (Fin e) J ℂ) : energy A = mass (A * Aᴴ) := by
  simp [mass,Matrix.trace,energy,Matrix.mul_apply,Complex.re_sum,norm2,pow_two]

theorem energy_mul (A : Matrix (Fin e) J ℂ) [DecidableEq J]
    (U : Matrix J J ℂ) (hu : U * Uᴴ = 1) : energy (A * U) = energy A := by
  rw [energy_eq,energy_eq,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A U,
    hu,Matrix.mul_one]

theorem pos_matrix {X : Loc (Fin e)} (h : positiveOp X) : Matrix.PosSemidef (X : Sq e) := by
  obtain ⟨d,A,rfl⟩ := h
  let B : Matrix (Fin d) (Fin e) ℂ := fun j i => A i j
  have b : (gram A : Sq e) = Bᴴ * B := by
    ext i j
    simp [Matrix.mul_apply,gram,B,Complex.star_def]
  rw [b]
  exact posSemidef_conjTranspose_mul_self _

theorem roots_close {X Y H G : Loc (Fin e)} (x : positiveOp X) (y : positiveOp Y)
    (h : positiveOp H) (g : positiveOp G) (eq : X-Y = H-G) :
    energy ((pos_matrix x).sqrt - (pos_matrix y).sqrt) ≤ traceR H + traceR G := by
  have a := pos_matrix x
  have b := pos_matrix y
  rw [energy_eq,conjTranspose_sub,a.posSemidef_sqrt.1.eq,b.posSemidef_sqrt.1.eq]
  have r := root_bound _ _ _ _ a.posSemidef_sqrt b.posSemidef_sqrt
    (pos_matrix h) (pos_matrix g) (by rw [a.sqrt_mul_self,b.sqrt_mul_self]; exact eq)
  simpa only [mass,traceR,Matrix.trace,Matrix.diag_apply,Complex.re_sum] using r

end Lockability.Instrument.Privacy
