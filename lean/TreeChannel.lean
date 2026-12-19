import TreeMass
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {I A B : Type} {r m p q e s l : ℕ}

def leafK (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) (t : Fin r) : Op (Joint m (sizePair p q)) I :=
  fun z u =>
    let ij := (pair p q).symm z.2
    productRows a b L R (t,z.1.2) ij.1 ij.2 u

def splitK (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) (J : Fin r → Split p q s l)
    (t : Fin r) (j : Fin l) : Op (Joint m (sizePair s 1)) I :=
  fun z u => ∑ ij : Fin p × Fin q,
    productRows a b L R (t,z.1.2) ij.1 ij.2 u *
      J t ij (((pair s 1).symm z.2).1,j)

variable [Fintype I]

def keepMap (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) (X : Loc I) :=
  ∑ t, back (leafK a b L R t) X

def splitMap (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) (J : Fin r → Split p q s l) (X : Loc I) :=
  ∑ t, ∑ j, back (splitK a b L R J t j) X

variable {a : I → A} {b : I → B} {L : Fin r → Final A m p}
    {R : Fin r → Final B m q} {P : Op I (Fin e)} {W : Output r m p q e}

theorem keep_action (g : generates a b L R P W) :
    keepMap a b L R (gram P) = gram (packed W) := by
  unfold generates at g
  funext x y
  conv_rhs => rw [gram,← Equiv.sum_comp (pair r e),Fintype.sum_prod_type]
  simp only [keepMap,sum_apply,← chain_gram,packed,Equiv.symm_apply_apply,gram,
    chain,leafK,g,mul_comm]

theorem split_action (g : generates a b L R P W) (J : Fin r → Split p q s l)
    (h : ∀ t, gram (J t) = identLoc) :
    splitMap a b L R J (gram P) = gram (packed (move W J h)) := by
  unfold generates at g
  have H (t : Fin r) (j : Fin l) (z : Joint m (sizePair s 1)) (u : Fin e) :
      chain (splitK a b L R J t j) P z u =
      moved W J (t,z.1.2) ((pair s 1).symm z.2).1 (pair l e (j,u)) := by
    simp only [moved,chain,splitK,row,Equiv.symm_apply_apply,g,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro ij _
    apply sum_congr rfl
    intro v _
    ring
  funext x y
  conv_rhs => rw [gram,← Equiv.sum_comp (pair r (sizePair l e)),Fintype.sum_prod_type]
  simp only [splitMap,sum_apply,← chain_gram,packed,Equiv.symm_apply_apply]
  apply sum_congr rfl
  intro t _
  conv_rhs => rw [← Equiv.sum_comp (pair l e),Fintype.sum_prod_type]
  simp only [gram,H,move]

-- The second constructor deliberately allows even joint shield isometries.
inductive TreeChannel [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (a : I → A) (b : I → B) (m : ℕ) :
    (p : ℕ) → (Loc I → Loc (Joint m p)) → Prop where
  | keep {r p q : ℕ} {L : Fin r → Final A m p} {R : Fin r → Final B m q}
      (run : Run L R (wire _) (wire _) univ) :
      TreeChannel a b m (sizePair p q) (keepMap a b L R)
  | discard {r p q s l : ℕ} {L : Fin r → Final A m p} {R : Fin r → Final B m q}
      (run : Run L R (wire _) (wire _) univ) (J : Fin r → Split p q s l)
      (h : ∀ t, gram (J t) = identLoc) :
      TreeChannel a b m (sizePair s 1) (splitMap a b L R J)

end Lockability.Instrument.Privacy

