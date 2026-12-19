import Instruments
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {r m p q e : ℕ}

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem tree_effect {L : Fin r → Final A m p} {R : Fin r → Final B m q}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op A X} {H : Op B Y} {S : Finset (Fin r)} (h : Run L R K H S)
    (a c : A) (b d : B) :
    ∑ t ∈ S, gram (L t) a c * gram (R t) b d = gram K a c * gram H b d := by
  induction h with
  | finish t U V hu hv el er =>
    rw [sum_singleton,el,er,chain_gram,chain_gram,hu,hv,back_id,back_id]
  | @left X Y U V _ _ _ _ _ _ _ _ K H S T J G h _ _ dis x y =>
    rw [sum_union dis,x,y,← add_mul]
    have g := congrFun (congrFun (split_gram K J G h) a) c
    simp only [Pi.add_apply] at g
    rw [g]
  | @right X Y U V _ _ _ _ _ _ _ _ K H S T J G h _ _ dis x y =>
    rw [sum_union dis,x,y,← mul_add]
    have g := congrFun (congrFun (split_gram H J G h) b) d
    simp only [Pi.add_apply] at g
    rw [g]

variable [Fintype I]
def productRows (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) (o : Outcomes r m) (i : Fin p) (j : Fin q) (u : I) :=
  L o.1 (a u) (o.2.1,i) * R o.1 (b u) (o.2.2,j)

def generates (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) (P : Op I (Fin e)) (W : Output r m p q e) :=
  ∀ o i j z, W.F o i j z = ∑ u, P u z * productRows a b L R o i j u

omit [Fintype I] in
theorem total_rows (a : I → A) (b : I → B) {L : Fin r → Final A m p}
    {R : Fin r → Final B m q} (h : Run L R (wire _) (wire _) univ) (u v : I) :
    (∑ o, ∑ i, ∑ j, (starRingEnd ℂ) (productRows a b L R o i j u) *
       productRows a b L R o i j v) = identLoc (a u) (a v) * identLoc (b u) (b v) := by
  have E := tree_effect h (a u) (a v) (b u) (b v)
  rw [wire_gram,wire_gram] at E
  rw [← E]
  simp only [Outcomes,Fintype.sum_prod_type,gram,productRows,map_mul,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro j _
  ring



abbrev leaves (r m p q : ℕ) := Outcomes r m × Fin p × Fin q

def leafMap (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) : Op I (leaves r m p q) :=
  fun u z => productRows a b L R z.1 z.2.1 z.2.2 u

omit [Fintype I] in
theorem leaf_effect (a : I → A) (b : I → B) {L : Fin r → Final A m p}
    {R : Fin r → Final B m q} (h : Run L R (wire _) (wire _) univ) :
    gram (leafMap a b L R) = fun u v => identLoc (a u) (a v) * identLoc (b u) (b v) := by
  funext u v
  rw [gram,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,leafMap]
  simpa only [Outcomes,Fintype.sum_prod_type] using total_rows a b h u v

def leafMass {Z : Type} [Fintype Z] (P : Op I (Fin e)) (K : Op I Z) :=
  tr (gram (chain (fun z u => P u z) K))

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem mass_eq (a : I → A) (b : I → B) (L : Fin r → Final A m p)
    (R : Fin r → Final B m q) (P : Op I (Fin e)) :
    leafMass P (leafMap a b L R) =
      ∑ o, ∑ i, ∑ j, ∑ z, norm2 (∑ u, P u z * productRows a b L R o i j u) := by
  simp only [leafMass,tr,gram,Complex.re_sum]
  rw [sum_comm]
  have H (z : ℂ) : ((starRingEnd ℂ) z * z).re = norm2 z := by simp [norm2,pow_two]
  simp only [H,leaves,Fintype.sum_prod_type,chain,leafMap]

theorem realize_tree {r' m' p' q' : ℕ} {a : I → A} {b : I → B}
    {L : Fin r → Final A m p} {R : Fin r → Final B m q}
    {U : Fin r' → Final A m' p'} {V : Fin r' → Final B m' q'}
    (h : Run L R (wire _) (wire _) univ) (g : Run U V (wire _) (wire _) univ)
    {P : Op I (Fin e)} {W : Output r' m' p' q' e} (w : generates a b U V P W) :
    ∃ Y, generates a b L R P Y := by
  have E : leafMass P (leafMap a b L R) = leafMass P (leafMap a b U V) := by
    rw [leafMass,leafMass,chain_gram,chain_gram,leaf_effect a b h,leaf_effect a b g]
  rw [mass_eq,mass_eq] at E
  unfold generates at w
  have N := W.normalized
  simp only [w] at N
  exact ⟨⟨fun o i j z => ∑ u, P u z * productRows a b L R o i j u,E.trans N⟩,fun _ _ _ _ => rfl⟩

end Lockability.Instrument.Privacy

