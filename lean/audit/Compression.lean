import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Finset Filter Module
namespace StageAudit
set_option autoImplicit false
variable {I V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

-- Exactly compress an unconditionally summable family without assuming
-- its sum already lies in the finite conic hull.
theorem finite_reweight {x : I → V} {y : V} (h : HasSum x y) :
    ∃ (s : Finset I) (w : I → ℝ), (∀ i, 0 < w i) ∧ ∑ i ∈ s, w i • x i = y := by
  classical
  obtain ⟨b,sub,eq,li⟩ := exists_linearIndependent ℝ (Set.range x)
  let W := Submodule.span ℝ (Set.range (Subtype.val : b → V))
  have E : W = Submodule.span ℝ (Set.range x) := by
    simpa only [W,Subtype.range_coe] using eq
  have mem (s : Finset I) : (∑ i ∈ s, x i) ∈ W := by
    rw [E]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self i)
  have hy : y ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto h
    (Eventually.of_forall mem)
  let D : Finset I → W := fun s => ⟨y - ∑ i ∈ s, x i,W.sub_mem hy (mem s)⟩
  have lim : Tendsto D atTop (nhds 0) := by
    apply tendsto_subtype_rng.mpr
    have l : Tendsto (fun s : Finset I => ∑ i ∈ s, x i) atTop (nhds y) := h
    simpa only [sub_self] using (tendsto_const_nhds (x := y)).sub l
  let B : Basis b ℝ W := Basis.span li
  letI := li.finite
  letI := Fintype.ofFinite b
  choose f hf using fun i : b => sub i.property
  have inj : Function.Injective f := fun i j hij =>
    Subtype.ext ((hf i).symm.trans ((congrArg x hij).trans (hf j)))
  have small : ∀ᶠ s in atTop, ∀ i : b, -1 < B.coord i (D s) := by
    apply eventually_all.mpr
    intro i
    have g := (B.coord i).continuous_of_finiteDimensional.continuousAt.tendsto.comp lim
    exact g.eventually (lt_mem_nhds (by simp))
  obtain ⟨s,hs,c⟩ := ((eventually_ge_atTop (univ.image f)).and small).exists
  let w : I → ℝ := fun j => 1 + ∑ i : b, if f i = j then B.coord i (D s) else 0
  refine ⟨s,w,?_,?_⟩
  · intro j
    by_cases a : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := a
      simp only [w,inj.eq_iff,sum_ite_eq',mem_univ,if_true]
      linarith [c i]
    · push_neg at a
      simp [w,a]
  · have H : (∑ i : b, B.coord i (D s) • x (f i)) = y - ∑ j ∈ s, x j := by
      have g := congrArg W.subtype (B.sum_repr (D s))
      have C (i : b) : W.subtype (B i) = x (f i) := (Basis.span_apply li i).trans (hf i).symm
      simp only [map_sum,map_smul,C] at g
      exact g
    simp only [w,add_smul,one_smul,sum_add_distrib,Finset.sum_smul,ite_smul,zero_smul]
    rw [sum_comm (s := s) (t := univ)]
    have m (i : b) : f i ∈ s := hs (mem_image_of_mem f (mem_univ i))
    simp only [sum_ite_eq,m,if_true,H,add_sub_cancel]
end StageAudit
#print axioms StageAudit.finite_reweight

namespace StageAudit
variable {I V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem bounded_reweight {x : I → V} {y : V} (h : HasSum x y) :
    ∃ (s : Finset I) (w : I → ℝ), s.card ≤ FiniteDimensional.finrank ℝ V ∧
      (∀ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i • x i = y := by
  classical
  let P : ℕ → Prop := fun n => ∃ (s : Finset I) (w : I → ℝ), s.card = n ∧
    (∀ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i • x i = y
  have H : ∃ n, P n := by
    obtain ⟨s,w,a,b⟩ := finite_reweight h
    exact ⟨_,s,w,rfl,fun i _ => a i,b⟩
  obtain ⟨s,w,cs,p,e⟩ := Nat.find_spec H
  refine ⟨s,w,?_,p,e⟩
  suffices li : LinearIndependent ℝ (fun i : s => x i) by
    simpa only [Fintype.card_coe] using li.fintype_card_le_finrank
  by_contra nl
  obtain ⟨u,hu,i,hi⟩ := Fintype.not_linearIndependent_iff.mp nl
  have A : ∃ g : I → ℝ, ∑ j ∈ s, g j • x j = 0 ∧ 0 < g i := by
    let v : I → ℝ := fun j => if hj : j ∈ s then u ⟨j,hj⟩ else 0
    have a : ∑ j ∈ s, v j • x j = 0 := by
      rw [← sum_attach]
      simpa [v] using hu
    rcases hi.lt_or_lt with b|b
    · exact ⟨fun j => -v j,by simp [neg_smul,a],by simpa [v]⟩
    · exact ⟨v,a,by simpa [v]⟩
  obtain ⟨g,hg,gi⟩ := A
  obtain ⟨j,hj,minj⟩ := exists_min_image (s.filter (fun t => 0 < g t))
    (fun t => w t / g t) ⟨i,mem_filter.mpr ⟨i.property,gi⟩⟩
  obtain ⟨js,gj⟩ := mem_filter.mp hj
  let a := w j / g j
  let z := fun t => w t - a*g t
  have ha : 0 < a := div_pos (p j js) gj
  have nz (t : I) (ht : t ∈ s) : 0 ≤ z t := by
    apply sub_nonneg.mpr
    rcases le_or_lt (g t) 0 with q|q
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le q).trans (p t ht).le
    · exact (le_div_iff₀ q).mp (minj t (mem_filter.mpr ⟨ht,q⟩))
  let t := s.filter (fun i => 0 < z i)
  have lt : t.card < s.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _,fun sub => ?_⟩
    have hh := (mem_filter.mp (sub js)).2
    simp [z,a,div_mul_cancel₀ _ gj.ne'] at hh
  apply (not_le.mpr (lt.trans_eq cs))
  apply Nat.find_min' H
  refine ⟨t,z,rfl,fun k hk => (mem_filter.mp hk).2,?_⟩
  have r : ∑ i ∈ t, z i • x i = ∑ i ∈ s, z i • x i := by
    apply sum_filter_of_ne
    intro k hk neq
    exact (nz k hk).lt_of_ne (fun he => neq (by rw [← he,zero_smul]))
  rw [r]
  simp only [z,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hg,e,smul_zero,sub_zero]
end StageAudit
#print axioms StageAudit.bounded_reweight

namespace StageAudit

-- The coordinate count is a parameter. Encoding physical continuation
-- maps and proving the completeness identity are separate obligations.
theorem node_reweight {I W : Type} [AddCommGroup W] [Module ℝ W]
    {m D : ℕ} {x : I → Fin (m * D^4) → ℝ} {y : Fin (m * D^4) → ℝ}
    (h : HasSum x y) (L : (Fin (m * D^4) → ℝ) →ₗ[ℝ] W)
    (effect : I → W) (unit : W) (branch : ∀ i, L (x i) = effect i)
    (total : L y = unit) :
    ∃ (s : Finset I) (w : I → ℝ), s.card ≤ m * D^4 ∧
      (∀ i ∈ s, 0 < w i) ∧ (∑ i ∈ s, w i • x i) = y ∧
      (∑ i ∈ s, w i • effect i) = unit := by
  obtain ⟨s,w,b,p,e⟩ := bounded_reweight h
  refine ⟨s,w,?_,p,e,?_⟩
  · simpa only [FiniteDimensional.finrank_pi,Fintype.card_fin] using b
  · simpa only [map_sum,map_smul,branch,total] using congrArg L e
end StageAudit
#print axioms StageAudit.node_reweight
