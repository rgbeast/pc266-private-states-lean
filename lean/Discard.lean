import Transcript
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {r m p q e f s l : ℕ}

def dropEnv (d : Fin l × Fin e ≃ Fin f) (M : Loc (Fin f)) : Loc (Fin e) :=
  ∑ i, cut d i M

theorem drop_pos (d : Fin l × Fin e ≃ Fin f) {M : Loc (Fin f)} (h : positiveOp M) :
    positiveOp (dropEnv d M) := by
  suffices ∀ S : Finset (Fin l), positiveOp (∑ i ∈ S, cut d i M) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0,fun _ _ => 0,by funext i j; simp [gram]⟩
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact positive_add (cut_positive d i h) ih

theorem drop_trace (d : Fin l × Fin e ≃ Fin f) (M : Loc (Fin f)) :
    traceR (dropEnv d M) = traceR M := by
  rw [← cut_trace d M]
  simp only [dropEnv,traceR,sum_apply,Complex.re_sum]
  rw [sum_comm]

theorem drop_secret (d : Fin l × Fin e ≃ Fin f) (W : Output r m p q e)
    (Y : Output r m s 1 f) (E : ∀ o, eve W o = dropEnv d (eve Y o))
    {δ : ℝ} (g : Secret Y δ) : Secret W δ := by
  obtain ⟨V,hv,vt,H,G,hp,gp,eq,c⟩ := g
  refine ⟨fun t => dropEnv d (V t),fun t => drop_pos d (hv t),?_,
    fun o => dropEnv d (H o),fun o => dropEnv d (G o),
    fun o => drop_pos d (hp o),fun o => drop_pos d (gp o),?_,?_⟩
  · simpa only [drop_trace] using vt
  · intro o
    have D := congrArg (dropEnv d) (eq o)
    rw [E]
    funext a b
    have F := congrFun (congrFun D a) b
    by_cases k : o.2.1 = o.2.2 <;>
      simpa only [dropEnv,cut,sum_apply,Pi.sub_apply,idealEve,k,if_true,if_false,
        sum_sub_distrib,sum_const_zero,sum_div] using F
  · simpa only [drop_trace] using c

-- A joint isometry acts only on the shield. Allowing joint maps enlarges
-- the family for the upper bound. No such map is needed to measure the keys.
abbrev Split (p q s l : ℕ) := Op (Fin p × Fin q) (Fin s × Fin l)
def row (W : Output r m p q e) (o : Outcomes r m) : Op (Fin e) (Fin p × Fin q) :=
  fun a ij => W.F o ij.1 ij.2 a

theorem row_eve (W : Output r m p q e) (o : Outcomes r m) (a b : Fin e) :
    gram (row W o) b a = eve W o a b := by
  simp only [gram,row,eve,Fintype.sum_prod_type,mul_comm]

def moved (W : Output r m p q e) (J : Fin r → Split p q s l)
    (o : Outcomes r m) (i : Fin s) (a : Fin (sizePair l e)) :=
  let z := (pair l e).symm a
  chain (row W o) (J o.1) z.2 (i,z.1)

theorem moved_block (W : Output r m p q e) (J : Fin r → Split p q s l)
    (h : ∀ t, gram (J t) = identLoc) (o : Outcomes r m) (a b : Fin e) :
    eve W o a b = ∑ z : Fin l, ∑ i : Fin s,
      moved W J o i (pair l e (z,a)) *
      (starRingEnd ℂ) (moved W J o i (pair l e (z,b))) := by
  rw [← row_eve, sum_comm]
  have D := chain_gram (row W o) (J o.1)
  rw [h,back_id] at D
  rw [← D]
  simp only [gram,Fintype.sum_prod_type,moved,Equiv.symm_apply_apply,mul_comm]

def move (W : Output r m p q e) (J : Fin r → Split p q s l)
    (h : ∀ t, gram (J t) = identLoc) : Output r m s 1 (sizePair l e) where
  F o i _ a := moved W J o i a
  normalized := by
    refine Eq.trans ?_ W.normalized
    apply sum_congr rfl
    intro o _
    change _ = W.law o
    rw [← eve_trace]
    simp only [Fin.sum_univ_one,traceR,moved_block W J h,Complex.re_sum]
    conv_lhs => rw [sum_comm,← Equiv.sum_comp (pair l e),Fintype.sum_prod_type,sum_comm]
    simp [norm2,pow_two]

theorem move_eve (W : Output r m p q e) (J : Fin r → Split p q s l)
    (h : ∀ t, gram (J t) = identLoc) (o : Outcomes r m) :
    eve W o = dropEnv (pair l e) (eve (move W J h) o) := by
  funext a b
  rw [moved_block W J h]
  simp only [dropEnv,cut,sum_apply,eve,move,Fin.sum_univ_one]

theorem discard_secure (W : Output r m p q e) (J : Fin r → Split p q s l)
    (h : ∀ t, gram (J t) = identLoc) (hm : 0 < (m:ℝ))
    {δ : ℝ} (hd : 0 < δ) (hl : δ < 1)
    (g : Pass (gram (packed (move W J h))) (δ^2)) : Secret W δ :=
  drop_secret (pair l e) W _ (move_eve W J h) (transcript_secure _ hm hd hl g)

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.discard_secure
