import stages.Adaptive
import stages.Tests
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

-- The key pair and the two local shield registers determine the bipartition.
def aligned (m p q : ℕ) : ShieldOut m p q ≃
    Fin (sizePair m p) × Fin (sizePair m q) where
  toFun z := (pair m p (z.1.2.1,((pair p q).symm z.2).1),
    pair m q (z.1.2.2,((pair p q).symm z.2).2))
  invFun z := ((0,((pair m p).symm z.1).1,((pair m q).symm z.2).1),
    pair p q (((pair m p).symm z.1).2,((pair m q).symm z.2).2))
  left_inv z := by
    rcases z with ⟨⟨u,x,y⟩,v⟩
    have e : u = 0 := Subsingleton.elim _ _
    simp [e]
  right_inv z := by simp

theorem local_one_way [Fintype O] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {l r : Z → ℕ} (d : O ≃ X × Y)
    (U : ∀ z, Fin (l z + 1) → Loc X) (V : ∀ z, Fin (r z + 1) → Loc Y)
    (h : LocalRound U V) :
    OneWay d (fun z M => ∑ i, ∑ j, krausPair d (U z i) (V z j) M) :=
  ⟨_,_,U,V,h,fun _ _ => rfl⟩

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {a : I → A} {b : I → B}

def PhysicalSequence (a : I → A) (b : I → B)
    (P : Physical I (ShieldOut m p q) Z) :=
  ∃ (T : ℕ → Type) (J : ∀ n, Physical I (ShieldOut m p q) (T n))
    (C : ℕ → Physical I (ShieldOut m p q) Z),
    (∀ n, FiniteRounds a b m p q (J n).total) ∧
    (∀ n, LocalLink (aligned m p q) (J n).record (J (n+1)).record) ∧
    (∀ n, ∃ f, Groups (J n).record (C n).record f) ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, StateTest (C n) P δ

theorem sequence_linked {P : Physical I (ShieldOut m p q) Z}
    (h : PhysicalSequence a b P) :
    LinkedLimit (FineChannel a b m (sizePair p q))
      (fun L R => LocalLink (aligned m p q) L R) P.record := by
  obtain ⟨T,J,C,d,l,g,t⟩ := h
  refine ⟨T,fun n => (J n).record,fun n => (C n).record,
    fun n => finite_rounds_fine (d n),l,g,?_⟩
  intro δ hd
  obtain ⟨N,u⟩ := t δ hd
  exact ⟨N,fun n hn => (state_stabilized _ _ _).mp (u n hn)⟩

theorem sequence_valid {P : Physical I (ShieldOut m p q) Z}
    (h : PhysicalSequence a b P) {e : ℕ} (S : Op I (Fin e))
    (norm : ∀ E, TreeChannel a b m (sizePair p q) E → Valid (E (gram S))) :
    Valid (P.total (gram S)) := by
  obtain ⟨T,J,C,d,_⟩ := h
  have v := norm _ (fine_channel (finite_rounds_fine (d 0)))
  have t := congrArg Complex.re (physical_tp (J 0) (gram S))
  simp only [ctrace,Complex.re_sum] at t
  exact physical_valid P ⟨_,S,rfl⟩ (t.symm.trans v.2)

theorem sequence_finite {P : Physical I (ShieldOut m p q) Z}
    (h : PhysicalSequence a b P) {e : ℕ} (S : Op I (Fin e))
    (norm : ∀ E, TreeChannel a b m (sizePair p q) E → Valid (E (gram S))) :
    ByLinks S (FineChannel a b m (sizePair p q)) P.total :=
  ⟨sequence_valid h S norm,_,_,aligned m p q,Z,P.record,rfl,sequence_linked h⟩

variable {k n e : ℕ} {xs : List (Step (2*k))}

theorem residual_finite (S : Purification xs n e)
    {P : Physical (Input xs n) (ShieldOut m p q) Z}
    (h : PhysicalSequence Prod.fst Prod.snd P) :
    ByLinks S.psi (FineChannel Prod.fst Prod.snd m (sizePair p q)) P.total :=
  sequence_finite h S.psi (fun E w => (tree_base S E w).1)

theorem flagged_finite {P : Physical (Full xs n) (ShieldOut m p q) Z}
    (h : PhysicalSequence (readA xs n) (readB xs n) P) :
    ByLinks (seedSource xs n).psi (FineChannel (readA xs n) (readB xs n) m (sizePair p q)) P.total :=
  sequence_finite h _ (fun E w => (flag_base xs n _ _ E w).1)

theorem physical_private_approx (S : Purification xs n e)
    {P : Physical (Input xs n) (ShieldOut m p q) Z}
    (h : PhysicalSequence Prod.fst Prod.snd P) {ε δ : ℝ}
    (w : Pass (P.total (gram S.psi)) ε) (hd : 0 < δ) :
    ∃ M ∈ finiteOutputs xs n m (sizePair p q), Valid M ∧
      Near M (P.total (gram S.psi)) δ ∧ Pass M (δ+ε) :=
  linked_private_approx S (residual_finite S h) w hd

end Lockability.Instrument.Privacy

