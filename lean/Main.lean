import stages.Records

noncomputable section
namespace Lockability.Instrument.Privacy
set_option autoImplicit false

/-- The three rate predicates in Theorem 1 of the paper. -/
theorem three_rates {k : ℕ} (xs : List (Step (2*k))) (R : ℝ) :
    (UniformRate xs R ↔ SecureRate xs false R) ∧
    (Rate (operational xs) R ↔ SecureRate xs false R) :=
  ⟨uniform_iff xs R, operational_rate xs R⟩

/-- The same list witnesses both capacity statements. Capacities use nats. -/
theorem operational_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      capacity (operationalFlag xs) = k*Real.log 2 ∧
      capacity (operational xs) ≤ U (qdim k) θ := by
  obtain ⟨xs,l,d,h,_,b⟩ := private_bound k θ ht ht'
  refine ⟨xs,l,d,h,operational_initial xs,?_⟩
  rwa [operational_capacity,← capacity_eq]

end Lockability.Instrument.Privacy
