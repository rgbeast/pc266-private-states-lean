import stages.Assemble
import stages.Node
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

-- Depth is a bound. The branch alphabets are discrete, possibly infinite.
-- Outputs are described by their linear action on matrix units.
inductive Discrete (a : I → A) (b : I → B) (m p q : ℕ) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
      ℕ → Op A X → Op B Y → Table I (ShieldOut m p q) → Prop
  | done {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op A X} {H : Op B Y} {n : ℕ} (U : Final X m p) (V : Final Y m q)
      (hu : gram U = identLoc) (hv : gram V = identLoc) :
      Discrete a b m p q n K H (outerTable (localLeaf a b (chain K U) (chain H V)))
  | step {X Y D E Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
      [Countable Z] [Nonempty Z] {n : ℕ} {K : Op A X} {H : Op B Y}
      (U : Z → Op X D) (V : Z → Op Y E) (ok : Sender U V)
      (F : Z → Table I (ShieldOut m p q)) {G : Table I (ShieldOut m p q)}
      (series : HasSum F G)
      (next : ∀ z, Discrete a b m p q n (chain K (U z)) (chain H (V z)) (F z)) :
      Discrete a b m p q (n+1) K H G

variable {a : I → A} {b : I → B} [Fintype I] {n : ℕ}
theorem compile_discrete [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op A X} {H : Op B Y} {G : Table I (ShieldOut m p q)}
    (w : Discrete a b m p q n K H G) : Realized a b K H G := by
  classical
  induction w with
  | @done X Y _ _ _ _ K H _ U V hu hv =>
    refine ⟨1,fun _ => chain K U,fun _ => chain H V,?_,?_⟩
    · rw [show (univ : Finset (Fin 1)) = {0} by decide]
      exact Fine.finish _ U V hu hv rfl rfl
    · rw [Fintype.sum_unique]
  | step U V ok F series _ ih =>
    obtain ⟨s,c,d,ne,g,e⟩ := shrink_node ok series
    letI := ne.to_subtype
    rw [← e]
    exact assemble (fun i : s => U i) (fun i : s => V i)
      (fun i => c i) (fun i => d i) (fun i => F i) g (fun i => ih i)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def DiscreteChannel (a : I → A) (b : I → B) (m p q : ℕ)
    (E : Loc I → Loc (ShieldOut m p q)) :=
  ∃ n G, Discrete a b m p q n (wire _) (wire _) G ∧ E = act G

theorem discrete_finite {E : Loc I → Loc (ShieldOut m p q)}
    (h : DiscreteChannel a b m p q E) :
    FineChannel a b m (sizePair p q) E := by
  obtain ⟨n,G,w,rfl⟩ := h
  obtain ⟨r,L,R,run,v⟩ := compile_discrete w
  refine ⟨r,p,q,0,0,L,R,run,.inl ⟨rfl,?_⟩⟩
  change act G = keepMap a b L R
  rw [← v]
  funext M
  rw [table_sum]
  rfl

end Lockability.Instrument.Privacy

