import Privacy

noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {I : Type} {m p : ℕ}

theorem join_gram {a b : ℕ} (H : Op I (Fin a)) (G : Op I (Fin b)) :
    positiveJoint (gram H + gram G) := by
  let T := Fin a ⊕ Fin b
  let P : Op I (Fin a ⊕ Fin b) := fun i => Sum.elim (H i) (G i)
  have E : gram H + gram G = gram P := by
    funext i j
    simp [P,gram,Fintype.sum_sum_type]
  rw [E]
  refine ⟨Fintype.card T,fun i u => P i ((Fintype.equivFin T).symm u),?_⟩
  funext i j
  exact (Equiv.sum_comp (Fintype.equivFin T).symm
    (fun u => (starRingEnd ℂ) (P i u) * P j u)).symm

theorem triangle [Fintype I] {M N P : Loc I} {a b : ℝ}
    (h : Near M N a) (k : Near N P b) : Near M P (a+b) := by
  obtain ⟨_,_,H,G,E,c⟩ := h
  obtain ⟨_,_,J,K,F,d⟩ := k
  obtain ⟨u,U,hU⟩ := join_gram H J
  obtain ⟨v,V,hV⟩ := join_gram G K
  refine ⟨u,v,U,V,?_⟩
  rw [← hU,← hV,tr_plus,tr_plus]
  constructor
  · rw [← add_assoc,E,add_right_comm N, F]
    rw [add_assoc,add_comm (gram J)]
  · linarith

theorem refl [Fintype I] (M : Loc I) {a : ℝ} (ha : 0 ≤ a) : Near M M a := by
  refine ⟨0,0,fun _ _ => 0,fun _ _ => 0,rfl,?_⟩
  simp [tr,gram]
  linarith

def Valid (M : Loc (Joint m p)) := positiveJoint M ∧ tr M = 1

-- A family of available full key-and-shield outputs. Both sizes are fixed
-- before approximation. The shield dimension can change between blocks.
abbrev Family := (n m p : ℕ) → Set (Loc (Joint m p))

def closure (F : Family) : Family := fun n m p M =>
  Valid M ∧ ∀ η : ℝ, 0 < η → ∃ B ∈ F n m p, Valid B ∧ Near B M η

def Pass (M : Loc (Joint m p)) (ε : ℝ) :=
  ∃ (U : Control m p) (N : Loc (Joint m p)),
    (∀ o, gram (U o) = identLoc) ∧ Private U N ∧ Near M N ε

def Rate (F : Family) (R : ℝ) :=
  ∀ s < R, ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ n ≥ L,
    ∃ m p : ℕ, 0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
      ∃ M ∈ F n m p, Valid M ∧ Pass M ε

theorem approximate {F : Family} {n : ℕ} {M : Loc (Joint m p)}
    {ε η : ℝ} (h : M ∈ closure F n m p) (g : Pass M ε) (d : 0 < η) :
    ∃ B ∈ F n m p, Valid B ∧ Pass B (η+ε) := by
  obtain ⟨B,b,v,D⟩ := h.2 η d
  obtain ⟨U,N,u,w,y⟩ := g
  exact ⟨B,b,v,U,N,u,w,triangle D y⟩

theorem closure_rate (F : Family) (R : ℝ) : Rate (closure F) R ↔ Rate F R := by
  constructor
  · intro H s hs ε he
    obtain ⟨L,h⟩ := H s hs (ε/2) (half_pos he)
    refine ⟨L,fun n hn => ?_⟩
    obtain ⟨m,p,hm,r,M,b,_,g⟩ := h n hn
    refine ⟨m,p,hm,r,?_⟩
    simpa only [add_halves] using approximate b g (half_pos he)
  · intro H s hs ε he
    obtain ⟨L,h⟩ := H s hs ε he
    refine ⟨L,fun n hn => ?_⟩
    obtain ⟨m,p,hm,r,M,b,v,g⟩ := h n hn
    exact ⟨m,p,hm,r,M,⟨v,fun _ d => ⟨M,b,v,refl M d.le⟩⟩,v,g⟩

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.closure_rate


namespace Lockability.Instrument.Privacy

theorem rate_mono {F G : Family} (inc : ∀ n m p, F n m p ⊆ G n m p)
    {R : ℝ} (h : Rate F R) : Rate G R := by
  intro s hs ε he
  obtain ⟨L,H⟩ := h s hs ε he
  refine ⟨L,fun n hn => ?_⟩
  obtain ⟨m,p,hm,r,M,b,v,g⟩ := H n hn
  exact ⟨m,p,hm,r,M,inc n m p b,v,g⟩

theorem intermediate_rate {F G : Family} (inc : ∀ n m p, F n m p ⊆ G n m p)
    (approx : ∀ n m p, G n m p ⊆ closure F n m p) (R : ℝ) :
    Rate G R ↔ Rate F R :=
  ⟨fun h => (closure_rate F R).mp (rate_mono approx h),rate_mono inc⟩

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.intermediate_rate
