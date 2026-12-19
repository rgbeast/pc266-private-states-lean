import OutputClosure
import Optimality

noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {m p e : ℕ}

theorem read_secure (A : Amp m p e) (hn : tr (gram A) = 1)
    (hm : 0 < (m:ℝ)) {δ : ℝ} (hd : 0 < δ) (hl : δ < 1)
    (g : Pass (gram A) (δ^2)) : Secret (read A hn) δ := by
  obtain ⟨U,N,h,P,d⟩ := g
  have b := transfer U h hm (hn.trans P.2.1.symm) d
  have nt := (tr_rotate U h A).trans hn
  rw [accepts U hm P,test_read U A nt] at b
  have w := bell_to_secret (read (rotate U A) nt) hm δ hd hl b
  unfold Secret at w ⊢
  rw [eve_invariant U h A hn] at w
  exact w

-- Security for every finite purification of the approximating full output.
def Secure (M : Loc (Joint m p)) (δ : ℝ) :=
  ∀ (e : ℕ) (A : Amp m p e), gram A = M → ∀ hn : tr (gram A) = 1,
    Secret (read A hn) δ

theorem approximate_secure {F : Family} {n : ℕ} {M : Loc (Joint m p)}
    (hm : 0 < (m:ℝ)) {δ : ℝ} (hd : 0 < δ) (hl : δ < 1)
    (h : M ∈ closure F n m p) (g : Pass M (δ^2/2)) :
    ∃ B ∈ F n m p, Valid B ∧ Secure B δ := by
  obtain ⟨B,b,v,w⟩ := approximate h g (half_pos (pow_pos hd 2))
  rw [add_halves] at w
  refine ⟨B,b,v,?_⟩
  intro e A he hn
  exact read_secure A hn hm hd hl (he.symm ▸ w)

def MeasuredRate (F : Family) (R : ℝ) :=
  ∀ s < R, ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ n ≥ L,
    ∃ m p : ℕ, 0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
      ∃ M ∈ F n m p, Valid M ∧ Secure M ε

theorem measured_inclusion (F : Family) (R : ℝ) (h : Rate (closure F) R) :
    MeasuredRate F R := by
  intro s hs ε he
  let δ := min ε (1/2)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hl : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨L,G⟩ := h s hs (δ^2/2) (half_pos (pow_pos hd 2))
  refine ⟨L,fun n hn => ?_⟩
  obtain ⟨m,p,hm,r,M,b,_,g⟩ := G n hn
  obtain ⟨B,u,v,w⟩ := approximate_secure hm hd hl b g
  refine ⟨m,p,hm,r,B,u,v,?_⟩
  intro e A a t
  obtain ⟨V,j,k,H,J,x,y,z,c⟩ := w e A a t
  exact ⟨V,j,k,H,J,x,y,z,c.trans (mul_le_mul_of_nonneg_left
    (show δ ≤ ε from min_le_left _ _) (by norm_num))⟩

end Lockability.Instrument.Privacy

#print axioms Lockability.Instrument.Privacy.read_secure
#print axioms Lockability.Instrument.Privacy.approximate_secure
#print axioms Lockability.Instrument.Privacy.measured_inclusion
