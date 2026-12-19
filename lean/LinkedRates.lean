import Links
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {k : ℕ} {xs : List (Step (2*k))}

theorem linked_rate (xs : List (Step (2*k))) (j : ℕ) (R : ℝ) :
    Rate (linkedOutputs xs j) R ↔ SecureRate xs false R :=
  (intermediate_rate (linked_lower xs j) (linked_upper xs j) R).trans
    ((closure_rate _ _).symm.trans (closed_iff xs R))

theorem linked_capacity (xs : List (Step (2*k))) (j : ℕ) :
    capacity (linkedOutputs xs j) = capacity (closure (finiteOutputs xs)) := by
  simp only [capacity,linked_rate,closed_iff]

theorem linked_initial (xs : List (Step (2*k))) (j : ℕ) :
    capacity (linkedFlag xs j) = k * Real.log 2 := by
  have h := intermediate_rate (linked_flag_lower xs j) (linked_flag_upper xs j)
  rw [← initial_capacity xs]
  simp only [capacity,h,closure_rate]

theorem independent_rate (xs : List (Step (2*k))) (j : ℕ) (R : ℝ) :
    Rate (rounds xs j) R ↔ SecureRate xs false R :=
  (intermediate_rate (rounds_lower xs j) (rounds_upper xs j) R).trans
    ((closure_rate _ _).symm.trans (closed_iff xs R))

-- No access to the joint shield operation is needed for achievability.
def Keeps (xs : List (Step (2*k))) (F : Family) :=
  ∀ {n m r e : ℕ} (P : Protocol xs n r m) (S : Purification xs n e),
    gram (packed (result P S)) ∈ F n m (sizePair P.p P.q)

theorem retained_rate {F : Family} {j : ℕ} (lo : Keeps xs F)
    (hi : ∀ n m p, F n m p ⊆ linkedOutputs xs j n m p) (R : ℝ) :
    Rate F R ↔ SecureRate xs false R := by
  refine ⟨fun h => (linked_rate xs j R).mp (rate_mono hi h),?_⟩
  intro h s hs ε he
  obtain ⟨N,H⟩ := uniform_of_secure h s hs ε he
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨r,m,hm,a,P,M,b,g⟩ := H n hn
  obtain ⟨e,⟨S⟩⟩ := purification_exists xs n
  rw [← g e S] at b
  exact ⟨m,_,hm,a,_,lo P S,valid_packed _,b⟩

def HasDecoder (xs : List (Step (2*k))) (G : Family) :=
  ∀ n, gram (packed (runResult (seedSource xs n))) ∈
    G n (size k n) (sizePair (Instrument.Private xs n) (Instrument.Private xs n))

theorem retained_flag {G : Family} {j : ℕ} (lo : HasDecoder xs G)
    (hi : ∀ n m p, G n m p ⊆ linkedFlag xs j n m p) :
    capacity G = k * Real.log 2 := by
  have H : ∀ x ∈ insert (0:ℝ) {R | Rate G R}, x ≤ k * Real.log 2 := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    · exact upper (xs := xs) (rate_mono (linked_flag_upper xs j) (rate_mono hi h))
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) H)
    (le_csSup ⟨_,H⟩ (Set.mem_insert_of_mem _ ?_))
  intro s hs ε he
  refine ⟨1,fun n _ => ?_⟩
  let S := seedSource xs n
  obtain ⟨U,N,h,g,d⟩ := bell_private (runResult S) (size_pos k n) (flagged_exact S).2.1
  refine ⟨size k n,_,size_pos k n,?_,_,lo n,valid_packed _,U,N,h,g,?_⟩
  · rw [size_rate]
    exact mul_le_mul_of_nonneg_left hs.le (by positivity)
  · simpa only [zero_add] using triangle d (refl N he.le)

def linkedLoss (xs : List (Step (2*k))) (j : ℕ) :=
  (capacity (linkedFlag xs j) - capacity (linkedOutputs xs j)) / Real.log 2

theorem linked_loss_eq (xs : List (Step (2*k))) (j : ℕ) :
    linkedLoss xs j = lossBits xs := by
  rw [linkedLoss,lossBits,linked_capacity,linked_initial,initial_capacity]

theorem linked_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ j, capacity (linkedFlag xs j) = k*Real.log 2 ∧ f*k < linkedLoss xs j := by
  obtain ⟨θ,h,g,K,b⟩ := private_fraction f hf
  refine ⟨θ,h,g,K,fun k hk => ?_⟩
  obtain ⟨ys,l,d,a,_,w⟩ := b k hk
  exact ⟨ys,l,d,a,fun j => ⟨linked_initial ys j,by rwa [linked_loss_eq]⟩⟩

theorem linked_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ j, capacity (linkedFlag xs j) = k*Real.log 2 ∧ C < linkedLoss xs j := by
  obtain ⟨k,ys,d,a,_,w⟩ := private_gap C
  exact ⟨k,ys,d,a,fun j => ⟨linked_initial ys j,by rwa [linked_loss_eq]⟩⟩

end Lockability.Instrument.Privacy

