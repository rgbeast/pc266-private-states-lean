import FiniteStage
import audit.Compression
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

-- Input-first Kraus convention, conjugating the first amplitude index.
def singleCP [Fintype I] (K : Op I O) (M : Loc I) : Loc O :=
  back (fun z i => K i z) M

theorem single_positive [Fintype I] {R : Type} (K : Op I O)
    {M : Loc (R × I)} (h : positiveJoint M) :
    positiveJoint (amplify (singleCP K) M) := by
  obtain ⟨e,P,rfl⟩ := h
  let F : Op (R × O) (Fin e) := fun z t => ∑ i, K i z.2 * P (z.1,i) t
  refine ⟨e,F,?_⟩
  funext u v
  simp only [gram,F,amplify,singleCP,back,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem pos_sum_joint {f : Z → Loc O} (s : Finset Z)
    (h : ∀ i, positiveJoint (f i)) : positiveJoint (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0,fun _ _ => 0,by funext i j; simp [gram]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    obtain ⟨_,P,a⟩ := h i
    obtain ⟨_,Q,b⟩ := ih
    rw [a,b]
    exact join_gram P Q

variable [Fintype I] [Fintype O]

def krausOp (K : Fin r → Op I O) (M : Loc I) := ∑ t, singleCP (K t) M

omit [Fintype O] in
theorem kraus_cp {R : Type} (K : Fin r → Op I O)
    {M : Loc (R × I)} (h : positiveJoint M) :
    positiveJoint (amplify (krausOp K) M) := by
  have g : amplify (krausOp K) M = ∑ t, amplify (singleCP (K t)) M := by
    funext a b
    simp only [amplify,krausOp,sum_apply]
  rw [g]
  exact pos_sum_joint _ (fun i => single_positive (K i) h)

def ctrace (M : Loc O) := ∑ i, M i i
def testEffect (M X : Loc I) := ∑ i, ∑ j, X i j * M i j

theorem single_trace (K : Op I O) (M : Loc I) :
    ctrace (singleCP K M) = testEffect M (gram K) := by
  simp only [ctrace,singleCP,back,testEffect,gram,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]

theorem kraus_trace (K : Fin r → Op I O) (M : Loc I) :
    ctrace (krausOp K M) = testEffect M (∑ t, gram (K t)) := by
  have a : ctrace (krausOp K M) = ∑ t, ctrace (singleCP (K t) M) := by
    simp only [ctrace,krausOp,sum_apply]
    rw [sum_comm]
  rw [a]
  simp only [single_trace,testEffect,sum_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]

structure Physical (I O Z : Type) [Fintype I] [DecidableEq I] [Fintype O] where
  labels : Countable Z
  width : Z → ℕ
  K : ∀ t, Fin (width t) → Op I O
  complete : HasSum (fun t => ∑ i, gram (K t i)) identLoc
  total : Loc I → Loc O
  adds : ∀ M, HasSum (fun t => krausOp (K t) M) (total M)

variable [DecidableEq I]

def Physical.record (P : Physical I O Z) : RecordMap I O Z :=
  ⟨fun t => krausOp (P.K t),P.total,P.adds⟩

theorem physical_tp (P : Physical I O Z) (M : Loc I) :
    ctrace (P.total M) = ctrace M := by
  let t : Loc O →+ ℂ := ⟨⟨ctrace,by simp [ctrace]⟩,by
    intro X Y
    simp [ctrace,sum_add_distrib]⟩
  let g : Loc I →+ ℂ := ⟨⟨testEffect M,by simp [testEffect]⟩,by
    intro X Y
    simp [testEffect,add_mul,sum_add_distrib]⟩
  have a := (P.adds M).map t (by change Continuous (ctrace (O := O)); unfold ctrace; fun_prop)
  have b := P.complete.map g (by change Continuous (testEffect M); unfold testEffect; fun_prop)
  have e : t ∘ (fun z => krausOp (P.K z) M) = g ∘ (fun z => ∑ i, gram (P.K z i)) :=
    funext fun z => kraus_trace (P.K z) M
  rw [e] at a
  exact (a.unique b).trans (by change testEffect M identLoc = ctrace M; simp [testEffect,identLoc,ctrace,ite_mul])

end Lockability.Instrument.Privacy

