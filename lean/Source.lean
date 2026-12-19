import LocalLift
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
variable {k n r m e f p q s l : ℕ} {xs : List (Step (2*k))}

def ip {I : Type} [Fintype I] (x y : I → ℂ) :=
  ∑ a, (starRingEnd ℂ) (x a) * y a

def sq {I : Type} [Fintype I] (x : I → ℂ) := ∑ a, norm2 (x a)

theorem polar {I : Type} [Fintype I] (x y : I → ℂ) :
    2 * (ip x y).re = sq (fun a => x a + y a) - sq x - sq y ∧
    2 * (ip x y).im = sq x + sq y - sq (fun a => x a + y a * Complex.I) := by
  simp only [ip,sq,Complex.re_sum,Complex.im_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro i _ <;> simp [norm2] <;> ring

def applyRow (S : Purification xs n e) (x : Input xs n → ℂ) (a : Fin e) :=
  ∑ u, S.psi u a * x u

theorem same_ip (S : Purification xs n e) (T : Purification xs n f)
    (x y : Input xs n → ℂ) :
    ip (applyRow S x) (applyRow S y) = ip (applyRow T x) (applyRow T y) := by
  have d (z : Input xs n → ℂ) : sq (applyRow S z) = sq (applyRow T z) :=
    (S.reduced z).trans (T.reduced z).symm
  have add {b} (Q : Purification xs n b) (c : ℂ) :
      applyRow Q (fun u => x u + y u*c) = fun a => applyRow Q x a + applyRow Q y a*c := by
    funext a
    simp [applyRow,mul_add,sum_add_distrib,sum_mul,mul_assoc]
  have g := d (fun u => x u + y u * 1)
  have j := d (fun u => x u + y u * Complex.I)
  rw [add,add] at g j
  simp only [mul_one] at g
  obtain ⟨a,b⟩ := polar (applyRow S x) (applyRow S y)
  obtain ⟨c,h⟩ := polar (applyRow T x) (applyRow T y)
  rw [g,d x,d y] at a
  rw [j,d x,d y] at b
  exact Complex.ext (by linarith) (by linarith)

def Same (W : Output r m p q e) (Y : Output r m p q f) :=
  ∀ (o v : Outcomes r m) i j u w, ip (W.F o i j) (W.F v u w) = ip (Y.F o i j) (Y.F v u w)

theorem same_result (P : Protocol xs n r m) (S : Purification xs n e)
    (T : Purification xs n f) : Same (result P S) (result P T) :=
  fun o v i j u w => same_ip S T (coeff P o i j) (coeff P v u w)

theorem same_packed {W : Output r m p q e} {Y : Output r m p q f} (g : Same W Y) :
    gram (packed W) = gram (packed Y) := by
  funext i j
  unfold gram
  conv_lhs => rw [← Equiv.sum_comp (pair r e),Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp (pair r f),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  simp only [packed,Equiv.symm_apply_apply]
  exact g _ _ _ _ _ _

theorem same_move {W : Output r m p q e} {Y : Output r m p q f} (g : Same W Y)
    (J : Fin r → Split p q s l) (h : ∀ t, gram (J t) = identLoc) :
    Same (move W J h) (move Y J h) := by
  intro o v i j u w
  unfold ip
  conv_lhs => rw [← Equiv.sum_comp (pair l e),Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp (pair l f),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  simp only [move,moved,Equiv.symm_apply_apply,chain,row,map_sum,map_mul,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [mul_mul_mul_comm _ ((starRingEnd ℂ) (J _ _ _)) _ (J _ _ _),← sum_mul]
  rw [show (∑ t, (starRingEnd ℂ) (W.F o b.1 b.2 t) * W.F v a.1 a.2 t) = _
    from g o v b.1 b.2 a.1 a.2]
  rfl

end Lockability.Instrument.Privacy
