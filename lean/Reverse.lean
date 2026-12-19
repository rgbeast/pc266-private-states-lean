import Coherent
import PureDistance
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
variable {r m p q e : ℕ}

theorem shape_private (U : Control m p) (h : ∀ o, gram (U o) = identLoc)
    (hm : 0 < (m:ℝ)) (C A : Amp m p e) (E : rotate U C = A)
    (ha : tr (gram A) = 1)
    (shape : ∀ (o : Key m) (x : Fin m) (i : Fin p) (a : Fin e),
      A (o,i) a = if o.2.1 = o.2.2 then A (diag x,i) a else 0) :
    Private U (gram C) := by
  have hn : 0 < m := by exact_mod_cast hm
  let x : Fin m := ⟨0,hn⟩
  let S : Loc (Fin p) := fun i j =>
    (m:ℂ) * gram A (diag x,i) (diag x,j)
  have hp : positiveOp S := by
    let K : Op (Fin p) (Fin m × Fin e) :=
      fun i a => A (diag x,i) a.2
    have B : S = gram K := by
      funext i j
      simp [K,S,gram,Fintype.sum_prod_type]
    rw [B]
    exact gram_positive K
  have eq := fun o => shape o x
  have B (o v : Key m) (i j : Fin p) :
      gram A (o,i) (v,j) =
      if o.2.1 = o.2.2 ∧ v.2.1 = v.2.2 then S i j / (m:ℂ) else 0 := by
    have ne : (m:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    by_cases a : o.2.1 = o.2.2
    · by_cases b : v.2.1 = v.2.2
      · simp only [gram,eq o,eq v,a,b,and_self,if_true]
        exact (mul_div_cancel_left₀ _ ne).symm
      · simp [gram,eq v,b]
    · simp [gram,eq o,a]
  have t := ha
  rw [tr,Fintype.sum_prod_type] at t
  conv at t => enter [1,2,o,2,i]; rw [B]
  rw [sum_comm] at t
  have D (i : Fin p) :
      (∑ o : Key m, (if o.2.1 = o.2.2 ∧ o.2.1 = o.2.2 then S i i / (m:ℂ) else 0).re)
        = (S i i).re := by
    simp [Key,Outcomes,Fintype.sum_prod_type,apply_ite]
    field_simp
  simp only [D] at t
  have hc := tr_rotate U h C
  rw [E,ha] at hc
  refine ⟨⟨_,C,rfl⟩,hc.symm,S,hp,t,?_⟩
  rw [← chain_gram]
  change ∀ o v i j, gram (rotate U C) (o,i) (v,j) = _
  rw [E]
  exact B

theorem secret_to_private (W : Output r m p q e) (hm : 0 < (m:ℝ))
    {ε : ℝ} (he : 0 ≤ ε) (g : Secret W ε) :
    Pass (gram (coherent (pad W))) (Real.sqrt (2*ε)) := by
  obtain ⟨V,hv,vt,H,G,hp,gp,eq,c⟩ := g
  choose U B hu ub d using fun o => lift_one W V hv o (hp o) (gp o) (eq o)
  have E : rotate (control U) (coherent B) = coherent (target p q V) := by
    rw [control_action]
    exact congrArg coherent (funext ub)
  have pr := shape_private _ (control_ok U hu) hm _ _ E (target_normal V hv vt hm)
    (target_shape V)
  refine ⟨control U,gram (coherent B),control_ok U hu,pr,?_⟩
  apply pure_distance _ _ (coherent_normal W) pr.2.1 (Real.sqrt_nonneg _)
  rw [coherent_sub,coherent_mass,Real.sq_sqrt (by positivity : 0 ≤ 2*ε)]
  refine le_trans (sum_le_sum fun o _ => d o) ?_
  rwa [sum_add_distrib]

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.secret_to_private
