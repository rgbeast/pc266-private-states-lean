import stages.Operational
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

variable {k n e : ℕ} {xs : List (Step (2*k))}

def operational (xs : List (Step (2*k))) : Family :=
  fun n m d M => ∃ (e : ℕ) (S : Purification xs n e), Produced Prod.fst Prod.snd m S.psi d M

def operationalFlag (xs : List (Step (2*k))) : Family :=
  fun n m => Produced (readA xs n) (readB xs n) m (seedSource xs n).psi

theorem operational_upper (xs : List (Step (2*k))) (n m d : ℕ) :
    operational xs n m d ⊆ linkedOutputs xs 1 n m d := by
  rintro M ⟨e,S,h⟩
  cases h with
  | output g =>
    exact ⟨e,S,_,operational_inclusion (fun E w => (tree_base S E w).1) g,rfl⟩

theorem operational_flag_upper (xs : List (Step (2*k))) (n m d : ℕ) :
    operationalFlag xs n m d ⊆ linkedFlag xs 1 n m d := by
  intro M h
  change Produced (readA xs n) (readB xs n) m (seedSource xs n).psi d M at h
  cases h with
  | output g =>
    exact ⟨_,operational_inclusion (fun E w => (flag_base xs n _ _ E w).1) g,rfl⟩

theorem operational_keeps (xs : List (Step (2*k))) : Keeps xs (operational xs) := by
  intro n m r e P S
  have w : generates Prod.fst Prod.snd P.L P.R S.psi (result P S) := fun _ _ _ _ => rfl
  rw [← keep_action w]
  exact ⟨e,S,.output (p := P.p) (q := P.q) (Or.inl (.inl ⟨r,P.L,P.R,P.run,rfl⟩))⟩

theorem operational_decoder (xs : List (Step (2*k))) : HasDecoder xs (operationalFlag xs) := by
  intro n
  let S := seedSource xs n
  have w : generates (readA xs n) (readB xs n) (sender (repeated xs n))
      (receiver (repeated xs n)) S.psi (runResult S) := (flagged_exact S).1
  rw [← keep_action w]
  exact Produced.output (p := Instrument.Private xs n) (q := Instrument.Private xs n)
    (Or.inl (.inl ⟨_,_,_,repeated_run xs n,rfl⟩))

theorem operational_rate (xs : List (Step (2*k))) (R : ℝ) :
    Rate (operational xs) R ↔ SecureRate xs false R :=
  retained_rate (operational_keeps xs) (operational_upper xs) R

theorem operational_initial (xs : List (Step (2*k))) :
    capacity (operationalFlag xs) = k * Real.log 2 :=
  retained_flag (operational_decoder xs) (operational_flag_upper xs)

theorem operational_capacity (xs : List (Step (2*k))) :
    capacity (operational xs) = secureCapacity xs false := by
  simp only [capacity,secureCapacity,operational_rate]

def operationalLoss (xs : List (Step (2*k))) :=
  (capacity (operationalFlag xs) - capacity (operational xs)) / Real.log 2

theorem operational_loss (xs : List (Step (2*k))) :
    operationalLoss xs = lossBits xs := by
  rw [operationalLoss,lossBits,operational_initial,initial_capacity,operational_capacity,capacity_eq]

theorem operational_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      capacity (operationalFlag xs) = k*Real.log 2 ∧ f*k < operationalLoss xs := by
  obtain ⟨θ,h,g,K,b⟩ := private_fraction f hf
  refine ⟨θ,h,g,K,fun k hk => ?_⟩
  obtain ⟨ys,l,d,a,_,w⟩ := b k hk
  exact ⟨ys,l,d,a,operational_initial ys,by rwa [operational_loss]⟩

theorem operational_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      capacity (operationalFlag xs) = k*Real.log 2 ∧ C < operationalLoss xs := by
  obtain ⟨k,ys,d,a,_,w⟩ := private_gap C
  exact ⟨k,ys,d,a,operational_initial ys,by rwa [operational_loss]⟩

end Lockability.Instrument.Privacy

