import Loss
noncomputable section
open Finset
open scoped Matrix
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {I : Type} [Fintype I] {e : ℕ}
def blend (A B : Op I (Fin e)) (a b : ℝ) : Op I (Fin e) :=
  fun i j => (a:ℂ) * A i j + (b:ℂ) * B i j

omit [Fintype I] in
theorem blend_eq (A B : Op I (Fin e)) (a b : ℝ) (h : a^2-b^2=1) :
    gram A + gram (blend A B b a) = gram B + gram (blend A B a b) := by
  have hc : (a:ℂ)^2 - (b:ℂ)^2 = 1 := by exact_mod_cast h
  funext i j
  simp only [Pi.add_apply,gram,blend,map_add,map_mul,Complex.conj_ofReal,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  conv_lhs => lhs; rw [← one_mul (_ * A j z),← hc]
  conv_rhs => lhs; rw [← one_mul (_ * B j z),← hc]
  ring

theorem blend_cost (A B : Op I (Fin e)) (a b : ℝ) :
    tr (gram (blend A B a b)) + tr (gram (blend A B b a)) =
    (a+b)^2 * (tr (gram A)+tr (gram B)) - 2*a*b*tr (gram (A-B)) := by
  simp only [tr_gram,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [norm2,blend]
  ring

theorem pure_distance (A B : Op I (Fin e)) (ha : tr (gram A)=1) (hb : tr (gram B)=1)
    {t : ℝ} (ht : 0 ≤ t) (d : tr (gram (A-B)) ≤ t^2) : Near (gram A) (gram B) t := by
  rcases ht.eq_or_lt with z|h
  · have eq : A = B := by
      rw [← z,zero_pow (by decide : 2 ≠ 0),tr_gram] at d
      funext i j
      have nn (u : I) (v : Fin e) : 0 ≤ norm2 ((A-B) u v) :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have l := (single_le_sum (f := fun v => norm2 ((A-B) i v)) (fun v _ => nn i v)
        (mem_univ j)).trans ((single_le_sum (f := fun u => ∑ v, norm2 ((A-B) u v))
        (fun u _ => sum_nonneg fun v _ => nn u v) (mem_univ i)).trans d)
      simp only [norm2,Pi.sub_apply,Complex.sub_re,Complex.sub_im] at l
      apply Complex.ext <;> nlinarith [sq_nonneg ((A i j).re-(B i j).re),
        sq_nonneg ((A i j).im-(B i j).im)]
    rw [eq]
    exact refl _ ht
  let u := Real.sqrt (t/2)
  have up : 0 < u := Real.sqrt_pos.mpr (half_pos h)
  have us : u^2 = t/2 := Real.sq_sqrt (half_pos h).le
  let a := (u+u⁻¹)/2
  let b := (u-u⁻¹)/2
  have hab : a^2-b^2 = 1 := by
    dsimp only [a,b]
    field_simp
    ring
  refine ⟨_,_,blend A B a b,blend A B b a,blend_eq _ _ _ _ hab,?_⟩
  rw [blend_cost,ha,hb]
  have plus : (a+b)^2 = t/2 := by rw [show a+b=u by dsimp only [a,b];ring,us]
  rw [plus]
  have nn : 0 ≤ tr (gram (A-B)) := by
    rw [tr_gram]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases s : 0 ≤ a*b
  · nlinarith [mul_nonneg s nn]
  · have g : 2*a*b*t^2 ≥ -t := by
      rw [show t = 2*u^2 by linarith]
      dsimp only [a,b]
      field_simp
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [pow_nonneg up.le 8]
    linarith [mul_le_mul_of_nonpos_left d (show 2*a*b ≤ 0 by linarith)]

end Lockability.Instrument.Privacy
