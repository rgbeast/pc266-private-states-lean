import Source
import Distance

noncomputable section
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
variable {k n m r e f p q : ℕ} {xs : List (Step (2*k))}

theorem uniform_reverse (P : Protocol xs n r m) (S : Purification xs n e)
    (hm : 0 < (m:ℝ)) {ε : ℝ} (he : 0 ≤ ε) (g : Secret (result P S) ε)
    (T : Purification xs n f) :
    Pass (gram (packed (result (save e P) T))) (Real.sqrt (2*ε)) := by
  rw [← same_packed (same_result (save e P) S T)]
  exact protocol_reverse P S hm he g

theorem full_norm (P : Protocol xs n r m) (S : Purification xs n e)
    (hm : 0 < (m:ℝ)) {t : ℝ} (ht : 0 ≤ t) (g : Secret (result P S) (t/2))
    (T : Purification xs n f) :
    Pass (gram (packed (result (save e P) T))) ((2*Real.sqrt t)/2) := by
  have E : (2*Real.sqrt t)/2 = Real.sqrt (2*(t/2)) := by
    rw [show 2*(t/2)=t by ring]
    ring
  rw [E]
  exact uniform_reverse P S hm (by positivity) g T

-- Scalar conditions from (13) and (127) alone do not force (123).
-- This example concerns the estimates only, without a protocol claim.
theorem scalar_gap :
    ∃ t F d : ℝ, 0 < t ∧ t < 1 ∧ 0 ≤ F ∧ F ≤ 1 ∧ 0 ≤ d ∧
      1 - t/2 < F ∧ 1 - F ≤ d/2 ∧ (d/2)^2 ≤ 1 - F^2 ∧ 2*t < d^2 := by
  refine ⟨1/2,4/5,6/5,?_⟩
  norm_num

theorem as_approx (W : Output r m p q e) {ε : ℝ} (he : 0 ≤ ε)
    (g : Secret W ε) : Approximates false W ε := by
  refine ⟨_,_,W,?_⟩
  simp only [Bool.false_eq_true,if_false]
  exact ⟨spectral_self _ he,(secret_iff _ _).mpr g⟩

theorem to_secure {R : ℝ} (h : Rate (closure (finiteOutputs xs)) R) :
    SecureRate xs false R := by
  have G := measured_inclusion _ _ h
  intro s hs ε he
  obtain ⟨L,H⟩ := G s hs ε he
  refine ⟨L,fun n hn => ?_⟩
  obtain ⟨m,p,hm,a,M,b,_,w⟩ := H n hn
  change Reached xs n m p M at b
  cases b with
  | @output t e P S =>
    refine ⟨t,m,hm,a,P,fun f T => as_approx _ he.le ?_⟩
    exact reveal (pair t f) (result P T) _ (packed_eve _)
      (w _ _ (same_packed (same_result P T S)) (packed_normal _))
  | @discard t e z l P S J hJ =>
    refine ⟨t,m,hm,a,P,fun f T => as_approx _ he.le ?_⟩
    let Y := move (result P T) J hJ
    exact drop_secret (pair l f) (result P T) Y (move_eve _ J hJ)
      (reveal (pair t (sizePair l f)) Y _ (packed_eve Y)
        (w _ _ (same_packed (same_move (same_result P T S) J hJ)) (packed_normal Y)))

/-- A single finite protocol per block, retaining both local shields.
The same private-state witness works for every finite input purification. -/
def UniformRate (xs : List (Step (2*k))) (R : ℝ) :=
  ∀ s < R, ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ n ≥ L,
    ∃ r m : ℕ, 0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ ∃ P : Protocol xs n r m,
      ∃ M : Loc (Joint m (sizePair P.p P.q)), Pass M ε ∧
        ∀ (f : ℕ) (T : Purification xs n f), gram (packed (result P T)) = M

theorem uniform_of_secure {R : ℝ} (h : SecureRate xs false R) :
    UniformRate xs R := by
  intro s hs ε he
  let δ := ε^2/2
  obtain ⟨L,H⟩ := h s hs (δ/2) (by dsimp [δ]; positivity)
  refine ⟨L,fun n hn => ?_⟩
  obtain ⟨r,m,hm,a,P,g⟩ := H n hn
  obtain ⟨e,⟨S⟩⟩ := purification_exists xs n
  have sec : Secret (result P S) δ := approximate_pass false _ δ (g e S)
  refine ⟨r,m,hm,a,save e P,gram (packed (result (save e P) S)),?_,
    fun _ T => same_packed (same_result (save e P) T S)⟩
  have E := protocol_reverse P S hm (show 0 ≤ δ by dsimp [δ]; positivity) sec
  rw [show 2*δ=ε^2 by dsimp [δ]; ring, Real.sqrt_sq he.le] at E
  exact E

theorem uniform_inclusion {R : ℝ} (h : UniformRate xs R) :
    Rate (finiteOutputs xs) R := by
  intro s hs ε he
  obtain ⟨L,H⟩ := h s hs ε he
  refine ⟨L,fun n hn => ?_⟩
  obtain ⟨r,m,hm,a,P,M,b,g⟩ := H n hn
  obtain ⟨e,⟨S⟩⟩ := purification_exists xs n
  rw [← g e S] at b
  exact ⟨m,_,hm,a,_,Reached.output P S,⟨⟨_,_,rfl⟩,packed_normal _⟩,b⟩

theorem from_secure {R : ℝ} (h : SecureRate xs false R) :
    Rate (finiteOutputs xs) R := uniform_inclusion (uniform_of_secure h)

theorem uniform_iff (xs : List (Step (2*k))) (R : ℝ) :
    UniformRate xs R ↔ SecureRate xs false R :=
  ⟨fun h => to_secure ((closure_rate _ _).mpr (uniform_inclusion h)),uniform_of_secure⟩

theorem closed_iff (xs : List (Step (2*k))) (R : ℝ) :
    Rate (closure (finiteOutputs xs)) R ↔ SecureRate xs false R :=
  ⟨to_secure,fun h => (closure_rate _ _).mpr (from_secure h)⟩

theorem capacity_eq (xs : List (Step (2*k))) :
    capacity (closure (finiteOutputs xs)) = secureCapacity xs false := by
  simp only [capacity,secureCapacity,closed_iff]

end Lockability.Instrument.Privacy
