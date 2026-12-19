import LiftBlocks
noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {r m p q e : ℕ}

abbrev leftSize (r p e : ℕ) := Fintype.card (Fin r × (Fin p ⊕ Fin e))
abbrev rightSize (q : ℕ) := Fintype.card (Fin q ⊕ Unit)
abbrev leftPair (r p e : ℕ) := Fintype.equivFin (Fin r × (Fin p ⊕ Fin e))
abbrev rightPair (q : ℕ) := Fintype.equivFin (Fin q ⊕ Unit)
abbrev SpaceD (r p q e : ℕ) := sizePair (leftSize r p e) (rightSize q)
def bundle (r p q e : ℕ) : Fin r × Room p q e ≃ Fin (SpaceD r p q e) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (leftPair r p e) (rightPair q)).trans (pair _ _))
abbrev Blocks (r m p q e : ℕ) := Outcomes r m → Block p q e
abbrev Spin (r m p q e : ℕ) := Outcomes r m → Matrix (Room p q e) (Room p q e) ℂ

-- Keep a public record copy in the shield, the other one is held by Eve.
def coherent (A : Blocks r m p q e) :
    Amp m (SpaceD r p q e) (sizePair r e) := fun z b =>
  let u := (bundle r p q e).symm z.2
  let v := (pair r e).symm b
  if u.1 = v.1 then A (u.1,z.1.2) v.2 u.2 else 0

def control (U : Spin r m p q e) : Control m (SpaceD r p q e) :=
  fun o i j =>
    let u := (bundle r p q e).symm i
    let v := (bundle r p q e).symm j
    if u.1 = v.1 then U (u.1,o.2) u.2 v.2 else 0

theorem control_ok (U : Spin r m p q e) (h : ∀ o, U o * (U o)ᴴ = 1)
    (o : Key m) : gram (control U o) = identLoc := by
  funext i j
  obtain ⟨⟨t,x⟩,rfl⟩ := (bundle r p q e).surjective i
  obtain ⟨⟨s,y⟩,rfl⟩ := (bundle r p q e).surjective j
  rw [gram,← Equiv.sum_comp (bundle r p q e),Fintype.sum_prod_type]
  by_cases b : t = s
  · subst s
    have E := congrArg (fun M : Matrix (Room p q e) (Room p q e) ℂ => M y x) (h (t,o.2))
    simpa [control,identLoc,Matrix.mul_apply,Matrix.one_apply,Complex.star_def,
      apply_ite,ite_mul,mul_ite,mul_comm,eq_comm] using E
  · simp [control,identLoc,b,apply_ite,ite_mul,mul_ite]

theorem control_action (U : Spin r m p q e) (A : Blocks r m p q e) :
    rotate (control U) (coherent A) = coherent (fun o => A o * U o) := by
  funext z b
  rcases z with ⟨o,i⟩
  obtain ⟨⟨t,x⟩,rfl⟩ := (bundle r p q e).surjective i
  obtain ⟨⟨s,a⟩,rfl⟩ := (pair r e).surjective b
  rw [rotate_apply,← Equiv.sum_comp (bundle r p q e),Fintype.sum_prod_type]
  by_cases h : t = s
  · subst s
    simp [coherent,control,ite_mul,mul_ite,Matrix.mul_apply]
  · simp [coherent,control,ite_mul,mul_ite,h,Ne.symm h]

theorem coherent_mass (A : Blocks r m p q e) :
    tr (gram (coherent A)) = ∑ o, energy (A o) := by
  rw [tr_gram,Fintype.sum_prod_type]
  have h (o : Key m) : (∑ i, ∑ b, norm2 (coherent A (o,i) b)) =
      ∑ t : Fin r, energy (A (t,o.2)) := by
    rw [← Equiv.sum_comp (bundle r p q e),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro t _
    rw [energy,sum_comm (s := (univ : Finset (Fin e)))]
    apply sum_congr rfl
    intro j _
    rw [← Equiv.sum_comp (pair r e),Fintype.sum_prod_type]
    simp [coherent,apply_ite norm2,show norm2 0 = 0 by simp [norm2]]
  simp only [h]
  rw [sum_comm]
  simp only [Key,Outcomes,Fintype.sum_prod_type,Fin.sum_univ_one]

theorem coherent_sub (A B : Blocks r m p q e) :
    coherent A - coherent B = coherent (fun o => A o - B o) := by
  funext i a
  simp only [coherent,Pi.sub_apply,Matrix.sub_apply]
  split <;> simp


theorem coherent_normal (W : Output r m p q e) :
    tr (gram (coherent (pad W))) = 1 := by
  rw [coherent_mass]
  refine Eq.trans ?_ W.normalized
  apply sum_congr rfl
  intro o _
  rw [energy_eq,pad_eve]
  change _ = W.law o
  rw [← eve_trace]
  simp [mass,traceR,Matrix.trace,Complex.re_sum]

theorem target_normal (V : Fin r → Loc (Fin e)) (hv : ∀ t, positiveOp (V t))
    (vt : ∑ t, traceR (V t) = 1) (hm : 0 < (m:ℝ)) :
    tr (gram (coherent (target (m := m) p q V))) = 1 := by
  rw [coherent_mass,← vt,← ideal_total (fun t => traceR (V t)) hm]
  apply sum_congr rfl
  intro o _
  rw [energy_eq,target_sq V hv,← trace_ideal]
  simp [mass,traceR,Matrix.trace,Complex.re_sum]

theorem target_shape (V : Fin r → Loc (Fin e)) (o : Key m) (x : Fin m)
    (i : Fin (SpaceD r p q e)) (a : Fin (sizePair r e)) :
    coherent (target p q V) (o,i) a = if o.2.1 = o.2.2 then
      coherent (target p q V) (diag x,i) a else 0 := by
  obtain ⟨⟨t,z⟩,rfl⟩ := (bundle r p q e).surjective i
  obtain ⟨⟨s,w⟩,rfl⟩ := (pair r e).surjective a
  by_cases h : o.2.1 = o.2.2
  · have E : idealEve V (t,o.2) = idealEve V (t,x,x) := by funext u v; simp [idealEve,h]
    simp [coherent,target,diag,h,E]
  · have Z : idealEve V (t,o.2) = 0 := by funext u v; simp [idealEve,h]
    rcases z with ⟨u,j⟩
    cases u <;> cases j <;> simp [coherent,target,Z,root_zero,aux,h]

end Lockability.Instrument.Privacy
