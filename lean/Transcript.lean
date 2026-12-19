import Readout
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {r m p q e f : ℕ}

def cut (d : Fin r × Fin e ≃ Fin f) (t : Fin r) (B : Loc (Fin f)) : Loc (Fin e) :=
  fun a b => B (d (t,a)) (d (t,b))

theorem cut_positive (d : Fin r × Fin e ≃ Fin f) (t : Fin r)
    {B : Loc (Fin f)} (h : positiveOp B) : positiveOp (cut d t B) := by
  obtain ⟨a,A,rfl⟩ := h
  exact ⟨a,fun i => A (d (t,i)),rfl⟩

theorem cut_trace (d : Fin r × Fin e ≃ Fin f) (B : Loc (Fin f)) :
    ∑ t, traceR (cut d t B) = traceR B := by
  have h := Equiv.sum_comp d (fun i => (B i i).re)
  rw [Fintype.sum_prod_type] at h
  exact h

def splitE (d : Fin r × Fin e ≃ Fin f) (H : Key m → Loc (Fin f))
    (o : Outcomes r m) := cut d o.1 (H (0,o.2))

theorem split_trace (d : Fin r × Fin e ≃ Fin f) (H : Key m → Loc (Fin f)) :
    ∑ o, traceR (splitE d H o) = ∑ o, traceR (H o) := by
  unfold splitE
  rw [Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type,Fin.sum_univ_one]
  exact sum_congr rfl fun i _ => cut_trace d (H (0,i))

theorem reveal (d : Fin r × Fin e ≃ Fin f) (W : Output r m p q e)
    {s : ℕ} (Y : Output 1 m s 1 f) (matchE : eve W = splitE d (eve Y))
    {δ : ℝ} (g : Secret Y δ) : Secret W δ := by
  obtain ⟨V,hv,vt,H,G,hp,gp,eq,c⟩ := g
  rw [Fin.sum_univ_one] at vt
  refine ⟨fun t => cut d t (V 0),fun t => cut_positive d t (hv 0),
    (cut_trace d _).trans vt,splitE d H,splitE d G,
    fun o => cut_positive d o.1 (hp _),fun o => cut_positive d o.1 (gp _),?_,?_⟩
  · rw [matchE]
    intro o
    funext a b
    exact congrFun (congrFun (eq (0,o.2)) (d (o.1,a))) (d (o.1,b))
  · rwa [split_trace,split_trace]

abbrev sizePair (a b : ℕ) := Fintype.card (Fin a × Fin b)
def pair (a b : ℕ) := Fintype.equivFin (Fin a × Fin b)

-- Trace out the public history by including it in the purification.
def packed (W : Output r m p q e) : Amp m (sizePair p q) (sizePair r e) :=
  fun z a =>
    let ij := (pair p q).symm z.2
    let ta := (pair r e).symm a
    W.F (ta.1,z.1.2) ij.1 ij.2 ta.2

theorem packed_normal (W : Output r m p q e) : tr (gram (packed W)) = 1 := by
  rw [tr_gram,Fintype.sum_prod_type]
  have E (o : Key m) : (∑ u, ∑ a, norm2 (packed W (o,u) a)) =
      ∑ t, ∑ i, ∑ j, ∑ a, norm2 (W.F (t,o.2) i j a) := by
    rw [sum_comm,← Equiv.sum_comp (pair r e),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro t _
    rw [sum_comm,← Equiv.sum_comp (pair p q),Fintype.sum_prod_type]
    simp only [packed,Equiv.symm_apply_apply]
  simp only [E]
  rw [sum_comm]
  have h := W.normalized
  rw [Fintype.sum_prod_type] at h
  simpa only [Key,Outcomes,Fintype.sum_prod_type,Fin.sum_univ_one] using h

theorem packed_eve (W : Output r m p q e) :
    eve W = splitE (pair r e) (eve (read (packed W) (packed_normal W))) := by
  funext o a b
  simp only [splitE,cut,eve,read,Fin.sum_univ_one]
  conv_rhs => rw [← Equiv.sum_comp (pair p q),Fintype.sum_prod_type]
  simp only [packed,Equiv.symm_apply_apply]

theorem transcript_secure (W : Output r m p q e) (hm : 0 < (m:ℝ))
    {δ : ℝ} (hd : 0 < δ) (hl : δ < 1)
    (g : Pass (gram (packed W)) (δ^2)) : Secret W δ :=
  reveal (pair r e) W _ (packed_eve W) (read_secure _ (packed_normal W) hm hd hl g)

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.transcript_secure
