import ChannelClosure
import TreeChannel
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {k n m p e : ℕ} {xs : List (Step (2*k))}

def readA (xs : List (Step (2*k))) (n : ℕ) (u : Full xs n) : FlagAlice xs n :=
  fun l => regA (u.1 l) (u.2 l).1 (u.2 l).2

def readB (xs : List (Step (2*k))) (n : ℕ) (u : Full xs n) : FlagBob xs n :=
  fun l => regB (u.2 l).1 (u.2 l).2

abbrev flagTree (xs : List (Step (2*k))) (n m p : ℕ) :=
  TreeChannel (readA xs n) (readB xs n) m p

abbrev ordinaryTree (xs : List (Step (2*k))) (n m p : ℕ) :=
  TreeChannel (I := Input xs n) Prod.fst Prod.snd m p

def flagRounds (xs : List (Step (2*k))) (j : ℕ) : Family :=
  fun n m p => evaluated (seedSource xs n).psi (flagTree xs n m p) j

def rounds (xs : List (Step (2*k))) (j : ℕ) : Family :=
  fun n m p M => ∃ (e : ℕ) (S : Purification xs n e),
    M ∈ evaluated S.psi (ordinaryTree xs n m p) j

theorem valid_packed {r q : ℕ} (W : Output r m p q e) : Valid (gram (packed W)) :=
  ⟨⟨_,_,rfl⟩,packed_normal _⟩

theorem tree_base (S : Purification xs n e) :
    ∀ E, ordinaryTree xs n m p E → E (gram S.psi) ∈ closure (finiteOutputs xs) n m p := by
  intro E h
  cases h with
  | @keep r p q L R run =>
    let P : Protocol xs n r m := ⟨p,q,L,R,run⟩
    have w : generates Prod.fst Prod.snd L R S.psi (result P S) := fun _ _ _ _ => rfl
    rw [keep_action w]
    exact closure_member (Reached.output P S) (valid_packed _)
  | @discard r p q s l L R run J hJ =>
    let P : Protocol xs n r m := ⟨p,q,L,R,run⟩
    have w : generates Prod.fst Prod.snd L R S.psi (result P S) := fun _ _ _ _ => rfl
    rw [split_action w J hJ]
    exact closure_member (Reached.discard P S J hJ) (valid_packed _)

theorem flag_base (xs : List (Step (2*k))) (n m p : ℕ) :
    ∀ E, flagTree xs n m p E →
      E (gram (seedSource xs n).psi) ∈ closure (initial xs) n m p := by
  intro E h
  let S := seedSource xs n
  have a : generates (readA xs n) (readB xs n) (sender (repeated xs n))
      (receiver (repeated xs n)) S.psi (runResult S) := (flagged_exact S).1
  cases h with
  | keep run =>
    obtain ⟨W,w⟩ := realize_tree run (repeated_run xs n) a
    rw [keep_action w]
    exact closure_member (WithFlag.output _ _ run W w) (valid_packed _)
  | discard run J hJ =>
    obtain ⟨W,w⟩ := realize_tree run (repeated_run xs n) a
    rw [split_action w J hJ]
    exact closure_member (WithFlag.discard _ _ run W w J hJ) (valid_packed _)

theorem rounds_upper (xs : List (Step (2*k))) (j n m p : ℕ) :
    rounds xs j n m p ⊆ closure (finiteOutputs xs) n m p := by
  rintro M ⟨e,S,E,h,rfl⟩
  exact levels_inclusion (tree_base S) j E h

theorem flagRounds_upper (xs : List (Step (2*k))) (j n m p : ℕ) :
    flagRounds xs j n m p ⊆ closure (initial xs) n m p := by
  rintro M ⟨E,h,rfl⟩
  exact levels_inclusion (flag_base xs n m p) j E h

theorem rounds_lower (xs : List (Step (2*k))) (j n m p : ℕ) :
    finiteOutputs xs n m p ⊆ rounds xs j n m p := by
  intro M h
  change Reached xs n m p M at h
  cases h with
  | output P S =>
    have w : generates Prod.fst Prod.snd P.L P.R S.psi (result P S) := fun _ _ _ _ => rfl
    refine ⟨_,S,_,levels_finite ?_ (TreeChannel.keep P.run) j,keep_action w⟩
    rw [keep_action w]
    exact valid_packed _
  | discard P S J hJ =>
    have w : generates Prod.fst Prod.snd P.L P.R S.psi (result P S) := fun _ _ _ _ => rfl
    refine ⟨_,S,_,levels_finite ?_ (TreeChannel.discard P.run J hJ) j,split_action w J hJ⟩
    rw [split_action w J hJ]
    exact valid_packed _

theorem flagRounds_lower (xs : List (Step (2*k))) (j n m p : ℕ) :
    initial xs n m p ⊆ flagRounds xs j n m p := by
  intro M h
  change WithFlag xs n m p M at h
  cases h with
  | output L B run W hw =>
    have w : generates (readA xs n) (readB xs n) L B (seedSource xs n).psi W := hw
    refine ⟨_,levels_finite ?_ (TreeChannel.keep run) j,keep_action w⟩
    rw [keep_action w]
    exact valid_packed _
  | discard L B run W hw J hJ =>
    have w : generates (readA xs n) (readB xs n) L B (seedSource xs n).psi W := hw
    refine ⟨_,levels_finite ?_ (TreeChannel.discard run J hJ) j,split_action w J hJ⟩
    rw [split_action w J hJ]
    exact valid_packed _

end Lockability.Instrument.Privacy

