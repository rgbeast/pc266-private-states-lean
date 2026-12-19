import stages.Transfer
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

variable {T S : Type}

-- First keep the current label and the output label of the continuation.
-- A deterministic map can then forget or regroup those labels.
theorem group_children {l r : Z → ℕ}
    (W : ∀ z, Fin (l z + 1) → Fin (r z + 1) → RecordMap I O T)
    (J : RecordMap I O (Z × T)) {C : RecordMap I O S} (f : Z × T → S)
    (refined : ∀ z t M, J.branch (z,t) M = ∑ i, ∑ j, (W z i j).branch t M)
    (groups : Groups J C f) (M : Loc I) :
    HasSum (fun z => ∑ i, ∑ j, (W z i j).total M) (C.total M) := by
  rw [← groups_total groups]
  apply (J.adds M).prod_fiberwise
  intro z
  simp only [refined]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  exact (W z i j).adds M

-- Every leaf has a classical output. Internal histories need not have
-- the same alphabet as the instrument after grouping.
inductive Labelled [Fintype I] (a : I → A) (b : I → B) (m p q : ℕ) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
      {S : Type} → ℕ → Op A X → Op B Y → RecordMap I (ShieldOut m p q) S → Prop
  | done {X Y S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [DecidableEq S] {K : Op A X} {H : Op B Y} {n : ℕ}
      (U : Final X m p) (V : Final Y m q)
      (hu : gram U = identLoc) (hv : gram V = identLoc)
      (t : S) {C : RecordMap I (ShieldOut m p q) S}
      (out : ∀ z M, C.branch z M = if z = t then
        singleCP (localLeaf a b (chain K U) (chain H V)) M else 0) :
      Labelled a b m p q n K H C
  | step {X Y D E Z T S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
      [Countable Z] [Nonempty Z] [Countable T] {n : ℕ} {K : Op A X} {H : Op B Y}
      {l r : Z → ℕ} (U : ∀ z, Fin (l z + 1) → Op X D)
      (V : ∀ z, Fin (r z + 1) → Op Y E) (ok : LocalRound U V)
      (W : ∀ z, Fin (l z + 1) → Fin (r z + 1) → RecordMap I (ShieldOut m p q) T)
      (J : RecordMap I (ShieldOut m p q) (Z × T))
      (f : Z × T → S) {C : RecordMap I (ShieldOut m p q) S}
      (refined : ∀ z t M, J.branch (z,t) M = ∑ i, ∑ j, (W z i j).branch t M)
      (groups : Groups J C f)
      (next : ∀ z i j, Labelled a b m p q n (chain K (U z i)) (chain H (V z j)) (W z i j)) :
      Labelled a b m p q (n+1) K H C

variable [Fintype I] {a : I → A} {b : I → B}
theorem forget_labels [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op A X} {H : Op B Y} {n : ℕ} {C : RecordMap I (ShieldOut m p q) S}
    (h : Labelled a b m p q n K H C) : Adaptive a b m p q n K H C.total := by
  induction h with
  | @done X Y S _ _ _ _ _ K H n U V hu hv t C out =>
    have eq : C.total = singleCP (localLeaf a b (chain K U) (chain H V)) := by
      funext M
      have e := C.adds M
      simp only [out] at e
      exact e.unique (hasSum_ite_eq t _)
    rw [eq]
    exact .done U V hu hv
  | step U V ok W J f refined groups _ ih =>
    exact .step U V ok (fun z i j => (W z i j).total)
      (group_children W J f refined groups) ih

variable [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem single_output_reduction {P : Physical I (ShieldOut m p q) S} {n : ℕ}
    (h : Labelled a b m p q n (wire _) (wire _) P.record) :
    ∃ (r : ℕ) (L : Fin r → Final A m p) (R : Fin r → Final B m q),
       Fine L R (wire _) (wire _) univ ∧ P.total = keepMap a b L R :=
  finite_rounds_compile (a := a) (b := b) (m := m) (p := p) (q := q)
    ⟨n,forget_labels h⟩

def LabelledSequence (a : I → A) (b : I → B) (P : Physical I (ShieldOut m p q) S) :=
  ∃ (T : ℕ → Type) (J : ∀ n, Physical I (ShieldOut m p q) (T n))
    (C : ℕ → Physical I (ShieldOut m p q) S),
    (∀ n, ∃ r, Labelled a b m p q r (wire _) (wire _) (J n).record) ∧
    (∀ n, LocalLink (aligned m p q) (J n).record (J (n+1)).record) ∧
    (∀ n, ∃ f, Groups (J n).record (C n).record f) ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, StateTest (C n) P δ

theorem labelled_physical {P : Physical I (ShieldOut m p q) S}
    (h : LabelledSequence a b P) : PhysicalSequence a b P := by
  obtain ⟨T,J,C,d,l,g,t⟩ := h
  refine ⟨T,J,C,fun n => ?_,l,g,t⟩
  obtain ⟨r,w⟩ := d n
  exact ⟨r,forget_labels w⟩

theorem labelled_uniform {P : Physical I (ShieldOut m p q) S}
    (h : LabelledSequence a b P) {δ : ℝ} (hd : 0 < δ) :
    ∃ (r : ℕ) (L : Fin r → Final A m p) (R : Fin r → Final B m q),
      Fine L R (wire _) (wire _) univ ∧
      ∀ (e : ℕ) (F : Op I (Fin e)), tr (gram F) = 1 →
      Near (keepMap a b L R (gram F)) (P.total (gram F)) δ :=
  uniform_keep (labelled_physical h) hd


end Lockability.Instrument.Privacy

