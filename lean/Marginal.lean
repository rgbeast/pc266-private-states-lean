import Equivalence
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {T I : Type} {d : ℕ} {ε : ℝ}

def diagonalCost (V X : Loc (Fin d)) := ∑ i, |(back V X i i).re|

theorem cost_bound (V : Loc (Fin d)) (hv : orthRows V)
    {X Y : Loc (Fin d)} (hp : positiveOp X) (gp : positiveOp Y) :
    diagonalCost V (X-Y) ≤ traceR X + traceR Y := by
  rw [← back_trace hv X,← back_trace hv Y,diagonalCost,back_sub]
  unfold traceR
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have a := diag_pos (back_positive V hp) i
  have b := diag_pos (back_positive V gp) i
  simp only [Pi.sub_apply,Complex.sub_re,abs_le]
  constructor <;> linarith

theorem cost_finite {S : Type} [Fintype S] (V : Loc (Fin d)) (hv : orthRows V)
    {A B : S → Loc (Fin d)} (h : spectralClose A B ε) :
    diagonalCost V (∑ t, (A t - B t)) ≤ 2*ε := by
  classical
  obtain ⟨H,G,hp,gp,eq,c⟩ := spectral_close h
  have pos (P : S → Loc (Fin d)) (p : ∀ t, positiveOp (P t)) :
      positiveOp (∑ t, P t) := by
    suffices ∀ s : Finset S, positiveOp (∑ t ∈ s, P t) from this univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      exact ⟨0,fun _ _ => 0,by funext i j; simp [gram]⟩
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact positive_add (p i) ih
  simp only [eq,sum_sub_distrib]
  apply le_trans (cost_bound V hv (pos H hp) (pos G gp))
  have E (P : S → Loc (Fin d)) : traceR (∑ t, P t) = ∑ t, traceR (P t) := by
    simp only [traceR,sum_apply,Complex.re_sum]
    rw [sum_comm]
  rwa [E,E]

-- Finite partial sums suffice even when the classical alphabet is countable.
theorem erase_record [Fintype I] (b : Fin d ≃ I) {M N : Loc I}
    (p : positiveJoint M) (q : positiveJoint N)
    {A B : T → Loc (Fin d)}
    (a : HasSum A (relabel b M)) (c : HasSum B (relabel b N))
    (h : ∀ s : Finset T, spectralClose (fun t : s => A t) (fun t : s => B t) ε) :
    Near M N ε := by
  obtain ⟨v,hv⟩ := spectral_exists _ (herm_sub (gram_hermitian b p) (gram_hermitian b q))
  rw [spectral_near b M N ε v hv,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm ε]
  obtain ⟨_,V,_,u,_,e⟩ := hv
  have cont : Continuous (diagonalCost V) := by
    unfold diagonalCost back
    fun_prop
  have lim := cont.continuousAt.tendsto.comp (a.sub c)
  have g : diagonalCost V (relabel b M - relabel b N) ≤ 2*ε := by
    apply le_of_tendsto lim
    apply Eventually.of_forall
    intro s
    change diagonalCost V (∑ t ∈ s, (A - B) t) ≤ 2*ε
    have w := cost_finite V u (h s)
    rw [← Finset.sum_attach s (fun t => (A - B) t)]
    exact w
  simpa only [diagonalCost,← e,diagM,if_true,Complex.ofReal_re] using g

end Lockability.Instrument.Privacy

