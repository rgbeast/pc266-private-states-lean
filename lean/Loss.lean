import Flagged
noncomputable section
namespace Lockability.Instrument.Privacy
set_option autoImplicit false

theorem private_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      capacity (closure (initial xs)) = k*Real.log 2 ∧
      capacity (closure (finiteOutputs xs)) ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,b⟩ := closed_converse k θ ht ht'
  refine ⟨ys,l,d,discard ys,initial_capacity ys,?_⟩
  apply csSup_le (Set.insert_nonempty _ _)
  intro R hR
  rcases Set.mem_insert_iff.mp hR with rfl | h
  · exact upper_nonneg k θ ht'
  · exact b _ (fun _ _ _ => Set.Subset.rfl) R h

variable {k : ℕ}
def lossBits (xs : List (Step (2*k))) :=
  (capacity (closure (initial xs)) - capacity (closure (finiteOutputs xs))) / Real.log 2

theorem private_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      capacity (closure (initial xs)) = k*Real.log 2 ∧ f*k < lossBits xs := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  obtain ⟨ys,l,d,a,u,b⟩ := private_bound k θ h (by linarith)
  refine ⟨ys,l,d,a,u,?_⟩
  rw [lossBits,u,lt_div_iff (Real.log_pos (by norm_num : (1:ℝ)<2)),mul_assoc]
  exact H k hk _ b

theorem private_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      capacity (closure (initial xs)) = k*Real.log 2 ∧ C < lossBits xs := by
  obtain ⟨_,_,_,K,H⟩ := private_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,a,u,b⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,a,u,lt_trans ?_ b⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.private_bound
#print axioms Lockability.Instrument.Privacy.private_fraction
#print axioms Lockability.Instrument.Privacy.private_gap
