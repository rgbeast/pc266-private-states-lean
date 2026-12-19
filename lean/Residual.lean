import Discard

noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
variable {k : ℕ} {xs : List (Step (2*k))}

-- For a converse we can allow a choice of input purification at every block.
-- Either retain the entire shield or split off a discarded environment.
inductive Reached (xs : List (Step (2*k))) (n m : ℕ) :
    (p : ℕ) → Loc (Joint m p) → Prop where
  | output {r e : ℕ} (P : Protocol xs n r m) (S : Purification xs n e) :
      Reached xs n m (sizePair P.p P.q) (gram (packed (result P S)))

  | discard {r e s l : ℕ} (P : Protocol xs n r m) (S : Purification xs n e)
      (J : Fin r → Split P.p P.q s l) (h : ∀ t, gram (J t) = identLoc) :
      Reached xs n m (sizePair s 1) (gram (packed (move (result P S) J h)))

def finiteOutputs (xs : List (Step (2*k))) : Family :=
  fun n m p M => Reached xs n m p M

theorem closed_achievable {R : ℝ} (h : Rate (closure (finiteOutputs xs)) R) :
    Achievable xs false R := by
  have G := measured_inclusion _ _ h
  intro s hs ε he N
  obtain ⟨L,g⟩ := G s hs ε he
  let n := max L N
  obtain ⟨m,p,hm,r,M,b,_,w⟩ := g n (le_max_left _ _)
  change Reached xs n m p M at b
  cases b with
  | @output t e P S =>
    refine ⟨n,le_max_right _ _,t,m,e,hm,r,P,S,?_⟩
    exact reveal (pair t e) (result P S) _ (packed_eve _)
      (w _ _ rfl (packed_normal _))

  | @discard t e a l P S J hJ =>
    refine ⟨n,le_max_right _ _,t,m,e,hm,r,P,S,?_⟩
    let Y := move (result P S) J hJ
    exact drop_secret (pair l e) (result P S) Y (move_eve _ J hJ)
      (reveal (pair t (sizePair l e)) Y _ (packed_eve Y)
        (w _ _ rfl (packed_normal Y)))

theorem closed_converse (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ ys : List (Step (2*k)), ys.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := ys) (rho ys) ∧
      ∀ (G : Family), (∀ n m p, G n m p ⊆ closure (finiteOutputs ys) n m p) →
        ∀ R, Rate G R → R ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,b⟩ := tree_converse k θ ht ht'
  exact ⟨ys,l,d,fun _ inc R h => b false R (reduction
    (closed_achievable (rate_mono inc h)))⟩

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.closed_achievable
#print axioms Lockability.Instrument.Privacy.closed_converse
