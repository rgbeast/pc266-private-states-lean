import RoundOutputs
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {I O S T : Type}

-- X and Y refer to local Hilbert space bases. K has input as its first index.
def krausPair [Fintype O] {X Y : Type} (d : O ≃ X × Y)
    (L : Loc X) (R : Loc Y) (M : Loc O) : Loc O :=
  back (fun z u => L (d u).1 (d z).1 * R (d u).2 (d z).2) M

def OneWay [Fintype O] {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (d : O ≃ X × Y)
    (B : T → Loc O → Loc O) :=
  ∃ (l r : T → ℕ) (L : ∀ t, Fin (l t) → Loc X) (R : ∀ t, Fin (r t) → Loc Y),
    ((HasSum (fun t => ∑ i, gram (L t i)) identLoc ∧
      ∀ t, (∑ i, gram (R t i)) = identLoc) ∨
     (HasSum (fun t => ∑ i, gram (R t i)) identLoc ∧
      ∀ t, (∑ i, gram (L t i)) = identLoc)) ∧
    ∀ t M, B t M = ∑ i, ∑ j, krausPair d (L t i) (R t j) M

-- Each previous outcome chooses a sender, a conditional instrument
-- and a deterministic relabelling of the refined classical record.
def LocalLink [Fintype O] {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (d : O ≃ X × Y)
    (A : RecordMap I O S) (B : RecordMap I O T) :=
  ∃ (D : S → Type) (K : ∀ s, D s → Loc O → Loc O)
    (f : (Σ s, D s) → T), (∀ s, OneWay d (K s)) ∧
    ∀ M t, HasSum (fun u : {z // f z = t} =>
      K u.val.1 u.val.2 (A.branch u.val.1 M)) (B.branch t M)

variable [Fintype I] {m p e : ℕ}

def ByLinks (P : Op I (Fin e)) (finite : (Loc I → Loc (Joint m p)) → Prop)
    (E : Loc I → Loc (Joint m p)) :=
  Valid (E (gram P)) ∧ ∃ (u v : ℕ) (d : Joint m p ≃ Fin u × Fin v)
    (T : Type) (B : RecordMap I (Joint m p) T), E = B.total ∧
      LinkedLimit finite (fun A C => LocalLink d A C) B

theorem links_inclusion {P : Op I (Fin e)} {finite : (Loc I → Loc (Joint m p)) → Prop}
    {E : Loc I → Loc (Joint m p)} (h : ByLinks P finite E) :
    AtLimit P finite E := by
  obtain ⟨v,_,_,d,T,B,rfl,g⟩ := h
  exact linked_atLimit (link := fun A C => LocalLink d A C) v g

-- Retention is always permitted. The upper envelope also allows limits
-- of linked sequences with arbitrary completed finite tree realizations.
def linkedClass (P : Op I (Fin e)) (finite : (Loc I → Loc (Joint m p)) → Prop)
    (E : Loc I → Loc (Joint m p)) :=
  finite E ∨ ByLinks P finite E

theorem linked_inclusion {P : Op I (Fin e)} {finite : (Loc I → Loc (Joint m p)) → Prop}
    {F : Family} {n : ℕ} (base : ∀ E, finite E → E (gram P) ∈ closure F n m p)
    (j : ℕ) : ∀ E, levels P (linkedClass P finite) j E → E (gram P) ∈ closure F n m p := by
  apply levels_inclusion
  rintro E (h|h)
  · exact base _ h
  · exact channel_inclusion base (links_inclusion h)

variable {k n : ℕ} {xs : List (Step (2*k))}

def linkedOutputs (xs : List (Step (2*k))) (j : ℕ) : Family :=
  fun n m p M => ∃ (e : ℕ) (S : Purification xs n e),
    M ∈ evaluated S.psi (linkedClass S.psi (ordinaryTree xs n m p)) j

def linkedFlag (xs : List (Step (2*k))) (j : ℕ) : Family :=
  fun n m p => let P := (seedSource xs n).psi
               evaluated P (linkedClass P (flagTree xs n m p)) j

theorem linked_upper (xs : List (Step (2*k))) (j n m p : ℕ) :
    linkedOutputs xs j n m p ⊆ closure (finiteOutputs xs) n m p := by
  rintro M ⟨e,S,E,h,rfl⟩
  exact linked_inclusion (tree_base S) j E h

theorem linked_flag_upper (xs : List (Step (2*k))) (j n m p : ℕ) :
    linkedFlag xs j n m p ⊆ closure (initial xs) n m p := by
  rintro M ⟨E,h,rfl⟩
  exact linked_inclusion (flag_base xs n m p) j E h

theorem linked_lower (xs : List (Step (2*k))) (j n m p : ℕ) :
    finiteOutputs xs n m p ⊆ linkedOutputs xs j n m p := by
  intro M h
  obtain ⟨e,S,E,g,rfl⟩ := rounds_lower xs 0 n m p h
  exact ⟨e,S,E,levels_finite (tree_base S E g).1 (Or.inl g) j,rfl⟩

theorem linked_flag_lower (xs : List (Step (2*k))) (j n m p : ℕ) :
    initial xs n m p ⊆ linkedFlag xs j n m p := by
  intro M h
  obtain ⟨E,g,rfl⟩ := flagRounds_lower xs 0 n m p h
  exact ⟨E,levels_finite (flag_base xs n m p E g).1 (Or.inl g) j,rfl⟩

end Lockability.Instrument.Privacy

