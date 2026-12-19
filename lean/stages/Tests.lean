import stages.Coordinates
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

theorem positive_scale {M : Loc I} (g : positiveJoint M) {t : ℝ} (ht : 0 ≤ t) :
    positiveJoint (t • M) := by
  obtain ⟨e,P,rfl⟩ := g
  exact ⟨e,Real.sqrt t • P,by rw [scale_gram,Real.sq_sqrt ht]⟩

theorem tr_scale [Fintype I] (M : Loc I) (t : ℝ) : tr (t • M) = t * tr M := by
  simp [tr,Complex.real_smul,mul_sum]

theorem tr_zero_gram [Fintype I] (P : Op I (Fin r)) (h : tr (gram P) = 0) :
    gram P = 0 := by
  rw [tr_gram] at h
  have n (i : I) (j : Fin r) : 0 ≤ norm2 (P i j) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have E : P = 0 := by
    funext i j
    have t := (sum_eq_zero_iff_of_nonneg
      (fun k _ => sum_nonneg (fun l _ => n k l))).mp h i (mem_univ _)
    have u := (sum_eq_zero_iff_of_nonneg (fun l _ => n i l)).mp t j (mem_univ _)
    unfold norm2 at u
    apply Complex.ext <;> simp only [Pi.zero_apply,Complex.zero_re,Complex.zero_im] <;>
      nlinarith [sq_nonneg (P i j).re,sq_nonneg (P i j).im]
  rw [E]
  funext i j
  simp [gram]

theorem scaled_spectral [Fintype Z] {U V : Z → Loc (Fin r)} {δ t : ℝ}
    (ht : 0 ≤ t) (g : spectralClose U V δ) :
    spectralClose (t • U) (t • V) (δ*t) := by
  obtain ⟨H,G,hp,gp,eq,c⟩ := spectral_close g
  refine close_spectral ⟨t • H,t • G,fun i => positive_scale (hp i) ht,
    fun i => positive_scale (gp i) ht,?_,?_⟩
  · intro i
    simp only [Pi.smul_apply,← smul_sub,eq]
  · have ts (M : Loc (Fin r)) : traceR (t • M) = t * traceR M := tr_scale M t
    simp only [Pi.smul_apply,ts,← mul_sum,← mul_add]
    exact (mul_le_mul_of_nonneg_left c ht).trans_eq (by ring)

variable [Fintype I] [DecidableEq I] [Fintype O]

def probe (P : Physical I O Z) {d : ℕ} (b : Fin d ≃ Fin r × O)
    (M : Loc (Fin r × I)) (s : Finset Z) (t : s) :=
  relabel b (amplify (P.record.branch t) M)

theorem probe_scale (P : Physical I O Z) {d : ℕ} (b : Fin d ≃ Fin r × O)
    (M : Loc (Fin r × I)) (s : Finset Z) (a : ℝ) :
    probe P b (a • M) s = a • probe P b M s := by
  funext t i j
  simp only [probe,Physical.record,relabel,amplify,krausOp,singleCP,back,sum_apply,
    Pi.smul_apply,Complex.real_smul,mul_sum]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  ring

def StateTest (P Q : Physical I O Z) (δ : ℝ) :=
  ∀ (r d : ℕ) (b : Fin d ≃ Fin r × O) (M : Loc (Fin r × I)) (s : Finset Z),
    r = max 1 (Fintype.card I) → positiveJoint M → tr M = 1 →
    spectralClose (probe P b M s) (probe Q b M s) δ

theorem state_stabilized (P Q : Physical I O Z) (δ : ℝ) :
    StateTest P Q δ ↔ Stabilized P.record Q.record δ := by
  constructor
  · intro h r e d b W s hr
    let t := tr (gram W)
    have ht : 0 ≤ t := by
      change 0 ≤ tr (gram W)
      rw [tr_gram]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    change spectralClose (probe P b (gram W) s) (probe Q b (gram W) s) (δ*t)
    rcases ht.eq_or_lt with z|z
    · have E := tr_zero_gram W z.symm
      have zero (A : Physical I O Z) : probe A b (gram W) s = 0 := by
        have u := probe_scale A b (gram W) s 0
        rw [zero_smul,zero_smul] at u
        rwa [E]
      rw [zero,zero,← z,mul_zero]
      exact spectral_self _ le_rfl
    · have g := h r d b (t⁻¹ • gram W) s hr (positive_scale ⟨_,_,rfl⟩ (inv_nonneg.mpr ht))
        ((tr_scale _ _).trans (inv_mul_cancel₀ z.ne'))
      have a := scaled_spectral ht g
      rw [← probe_scale,← probe_scale,smul_smul,mul_inv_cancel₀ z.ne',one_smul] at a
      exact a
  · rintro h r d b M s hr ⟨e,W,rfl⟩ t
    have g := h r e d b W s hr
    rw [t,mul_one] at g
    exact g

theorem physical_valid (P : Physical I O Z) {M : Loc I}
    (p : positiveJoint M) (t : tr M = 1) :
    positiveJoint (P.total M) ∧ tr (P.total M) = 1 := by
  obtain ⟨e,K,rfl⟩ := p
  let J : Op (Unit × I) (Fin e) := fun i => K i.2
  obtain ⟨u,Q,h⟩ := physical_total_cp P (M := gram J) ⟨_,_,rfl⟩
  refine ⟨⟨u,fun i => Q ((),i),?_⟩,?_⟩
  · funext i j
    exact congrFun (congrFun h ((),i)) ((),j)
  · have a := congrArg Complex.re (physical_tp P (gram K))
    simp only [ctrace,Complex.re_sum] at a
    exact a.trans t

end Lockability.Instrument.Privacy

