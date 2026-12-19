import stages.Coordinates
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

theorem scale_chain [Fintype X] (K : Op A X) (U : Op X D) (c : ℝ) :
    chain (c • K) U = c • chain K U := by
  funext i j
  simp only [chain,Pi.smul_apply,Complex.real_smul,mul_assoc,mul_sum]

theorem chain_scale [Fintype X] (K : Op A X) (U : Op X D) (c : ℝ) :
    chain K (c • U) = c • chain K U := by
  funext i j
  simp only [chain,Pi.smul_apply,Complex.real_smul,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem graft {r' : ℕ} {L : Fin r → Final A m p} {R : Fin r → Final B m q}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op A X} {H : Op B Y} {S : Finset (Fin r)}
    (w : Fine L R K H S) (f : Fin r → Fin r') (inj : Function.Injective f)
    (c d : ℝ) (L' : Fin r' → Final A m p) (R' : Fin r' → Final B m q)
    (a : ∀ i, L' (f i) = c • L i) (b : ∀ i, R' (f i) = d • R i) :
    Fine L' R' (c • K) (d • H) (S.image f) := by
  induction w with
  | finish t U V hu hv el er =>
    rw [image_singleton]
    exact .finish _ U V hu hv (by rw [a,el,scale_chain]) (by rw [b,er,scale_chain])
  | send U V T ok dis _ ih =>
    rw [biUnion_image]
    refine Fine.send U V (fun i => (T i).image f) ok ?_ ?_
    · intro i j h
      apply disjoint_left.mpr
      intro z l g
      obtain ⟨u,hu,rfl⟩ := mem_image.mp l
      obtain ⟨v,hv,e⟩ := mem_image.mp g
      exact disjoint_left.mp (dis i j h) hu (inj e ▸ hv)
    · intro i
      rw [scale_chain,scale_chain]
      exact ih i

abbrev ShieldOut (m p q : ℕ) := Joint m (sizePair p q)

def localLeaf (a : I → A) (b : I → B) (U : Final A m p) (V : Final B m q) :
    Op I (ShieldOut m p q) :=
  fun i z => U (a i) (z.1.2.1,((pair p q).symm z.2).1) *
             V (b i) (z.1.2.2,((pair p q).symm z.2).2)

theorem leaf_scale (a : I → A) (b : I → B) (U : Final A m p) (V : Final B m q)
    (c d : ℝ) :
    outerTable (localLeaf a b (c • U) (d • V)) =
      ((c*d)^2) • outerTable (localLeaf a b U V) := by
  rw [← scale_outer]
  apply congrArg outerTable
  funext i z
  simp only [localLeaf,Pi.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  ring

end Lockability.Instrument.Privacy

