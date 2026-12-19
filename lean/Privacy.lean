import Instrument

noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m p e : ℕ}

-- The single dummy history allows Eve's index to include a coherent record.
abbrev Key (m : ℕ) := Outcomes 1 m
abbrev Joint (m p : ℕ) := Key m × Fin p
abbrev Amp (m p e : ℕ) := Op (Joint m p) (Fin e)
abbrev Control (m p : ℕ) := Key m → Loc (Fin p)
def diag (x : Fin m) : Key m := (0,x,x)

def tr {I : Type} [Fintype I] (M : Loc I) := ∑ i, (M i i).re

theorem tr_gram {I : Type} [Fintype I] (A : Op I (Fin e)) :
    tr (gram A) = ∑ i, ∑ a, norm2 (A i a) := by
  simp [tr,gram,Complex.re_sum,norm2,pow_two]

def liftU (U : Control m p) : Loc (Joint m p) :=
  fun z w => if z.1 = w.1 then U z.1 w.2 z.2 else 0

def rotate (U : Control m p) (A : Amp m p e) := chain (liftU U) A

theorem rotate_apply (U : Control m p) (A : Amp m p e) (o : Key m)
    (i : Fin p) (a : Fin e) :
    rotate U A (o,i) a = ∑ j, A (o,j) a * U o j i := by
  simp [rotate,chain,liftU,Joint,Fintype.sum_prod_type,ite_mul,mul_comm]

def rowsAt (A : Amp m p e) (o : Key m) : Op (Fin e) (Fin p) :=
  fun a i => A (o,i) a

theorem env_invariant (U : Control m p) (h : ∀ o, gram (U o) = identLoc)
    (A : Amp m p e) (o : Key m) :
    gram (rowsAt (rotate U A) o) = gram (rowsAt A o) := by
  have eq : rowsAt (rotate U A) o = chain (rowsAt A o) (U o) := by
    funext a i
    exact rotate_apply U A o i a
  rw [eq,chain_gram,h,back_id]

theorem tr_rotate (U : Control m p) (h : ∀ o, gram (U o) = identLoc)
    (A : Amp m p e) : tr (gram (rotate U A)) = tr (gram A) := by
  rw [tr_gram,tr_gram]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro o _
  have E := congrArg tr (env_invariant U h A o)
  rw [tr_gram,tr_gram] at E
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact E

def read (A : Amp m p e) (h : tr (gram A) = 1) : Output 1 m p 1 e where
  F o i _ a := A (o,i) a
  normalized := by
    rw [tr_gram,Fintype.sum_prod_type] at h
    simpa only [Fin.sum_univ_one] using h

theorem eve_invariant (U : Control m p) (h : ∀ o, gram (U o) = identLoc)
    (A : Amp m p e) (hn : tr (gram A) = 1) :
    eve (read (rotate U A) ((tr_rotate U h A).trans hn)) = eve (read A hn) := by
  funext o a b
  have E := congrFun (congrFun (env_invariant U h A o) b) a
  simpa only [eve,read,Fin.sum_univ_one,gram,rowsAt,mul_comm] using E

def score (M : Loc (Joint m p)) : ℝ :=
  ∑ i : Fin p, (∑ x : Fin m, ∑ y : Fin m, (M (diag x,i) (diag y,i)).re) / m

def test (U : Control m p) (M : Loc (Joint m p)) := score (back (liftU U) M)

theorem score_gram (A : Amp m p e) :
    score (gram A) = ∑ i, ∑ a, norm2 (∑ x, A (diag x,i) a) / m := by
  unfold score
  apply sum_congr rfl
  intro i _
  rw [← sum_div]
  congr 1
  simp only [gram,Complex.re_sum]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  symm
  simpa only [Complex.ofReal_one,one_mul,mul_one] using
    norm_expand (fun _ => 1) (fun x => A (diag x,i) a)

theorem test_read (U : Control m p) (A : Amp m p e) (hn : tr (gram (rotate U A)) = 1) :
    test U (gram A) = fidelity (read (rotate U A) hn) := by
  rw [test,← chain_gram,score_gram]
  simp only [fidelity,read,Fin.sum_univ_one,rotate,diag]


theorem cauchy (f : Fin m → ℂ) (hm : 0 < (m:ℝ)) :
    norm2 (∑ x, f x) / m ≤ ∑ x, norm2 (f x) := by
  have cs (g : Fin m → ℝ) : (∑ x, g x)^2 ≤ m * ∑ x, (g x)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) g
  rw [div_le_iff₀ hm]
  simp only [norm2,Complex.re_sum,Complex.im_sum,sum_add_distrib]
  rw [mul_comm, mul_add]
  exact add_le_add (cs _) (cs _)

theorem score_bounds (A : Amp m p e) (hm : 0 < (m:ℝ)) :
    0 ≤ score (gram A) ∧ score (gram A) ≤ tr (gram A) := by
  rw [score_gram,tr_gram,Fintype.sum_prod_type]
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun a _ =>
      div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hm.le
  calc
    _ ≤ ∑ i, ∑ a, ∑ x, norm2 (A (diag x,i) a) :=
      sum_le_sum fun i _ => sum_le_sum fun a _ => cauchy _ hm
    _ = ∑ x, ∑ i, ∑ a, norm2 (A (diag x,i) a) := by
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
    _ ≤ _ := by
      simp only [Key,Outcomes,Fintype.sum_prod_type,Fin.sum_univ_one]
      apply sum_le_sum
      intro x _
      exact single_le_sum (f := fun y => ∑ i, ∑ a, norm2 (A ((0,x,y),i) a))
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ x)

theorem bounds (U : Control m p) (h : ∀ o, gram (U o) = identLoc)
    (A : Amp m p e) (hm : 0 < (m:ℝ)) :
    0 ≤ test U (gram A) ∧ test U (gram A) ≤ tr (gram A) := by
  have b := score_bounds (rotate U A) hm
  rw [tr_rotate U h A] at b
  unfold test
  rw [← chain_gram]
  exact b

theorem test_add (U : Control m p) (M N : Loc (Joint m p)) :
    test U (M + N) = test U M + test U N := by
  simp only [test,score,back,Pi.add_apply,mul_add,sum_add_distrib,Complex.add_re,add_div]

theorem tr_plus {I : Type} [Fintype I] (M N : Loc I) :
    tr (M + N) = tr M + tr N := by
  simp [tr,sum_add_distrib]

-- Gram coordinates conjugate the first index. H and G certify a half trace norm bound.
def Near {I : Type} [Fintype I] (M N : Loc I) (ε : ℝ) : Prop :=
  ∃ (a b : ℕ) (H : Op I (Fin a)) (G : Op I (Fin b)),
    M + gram G = N + gram H ∧ tr (gram H) + tr (gram G) ≤ 2*ε

theorem transfer (U : Control m p) (h : ∀ o, gram (U o) = identLoc)
    (hm : 0 < (m:ℝ)) {M N : Loc (Joint m p)} (hn : tr M = tr N)
    {ε : ℝ} (d : Near M N ε) : test U N - ε ≤ test U M := by
  obtain ⟨a,b,H,G,E,c⟩ := d
  have t := congrArg tr E
  rw [tr_plus,tr_plus,hn] at t
  have v := congrArg (test U) E
  rw [test_add,test_add] at v
  linarith [(bounds U h H hm).1,(bounds U h G hm).2]

def positiveJoint {I : Type} (M : Loc I) := ∃ (a : ℕ) (A : Op I (Fin a)), M = gram A

-- Untwisting yields a maximally entangled key tensor a normalized shield.
def Private (U : Control m p) (M : Loc (Joint m p)) : Prop :=
  positiveJoint M ∧ tr M = 1 ∧ ∃ S : Loc (Fin p), positiveOp S ∧ traceR S = 1 ∧
    ∀ o v i j, back (liftU U) M (o,i) (v,j) =
      if o.2.1 = o.2.2 ∧ v.2.1 = v.2.2 then S i j / (m:ℂ) else 0

theorem accepts (U : Control m p) {M : Loc (Joint m p)} (hm : 0 < (m:ℝ))
    (g : Private U M) : test U M = 1 := by
  obtain ⟨_,_,S,_,t,E⟩ := g
  unfold test score
  have l (i : Fin p) :
      (∑ x : Fin m, ∑ y : Fin m, (back (liftU U) M (diag x,i) (diag y,i)).re) /
        m = (S i i).re := by
    simp [E,diag]
    field_simp
  simp only [l]
  exact t

end Lockability.Instrument.Privacy
