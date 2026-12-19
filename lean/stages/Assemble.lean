import stages.Graft
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def Realized (a : I → A) (b : I → B) (K : Op A X) (H : Op B Y)
    (G : Table I (ShieldOut m p q)) :=
  ∃ (r : ℕ) (L : Fin r → Final A m p) (R : Fin r → Final B m q),
    Fine L R K H univ ∧ (∑ t, outerTable (localLeaf a b (L t) (R t))) = G

theorem assemble [Fintype Z] [Nonempty Z] [DecidableEq Z]
    {a : I → A} {b : I → B} {K : Op A X} {H : Op B Y}
    (U : Z → Op X D) (V : Z → Op Y E) (c d : Z → ℝ)
    (F : Z → Table I (ShieldOut m p q))
    (ok : (((∑ z, gram (c z • U z)) = identLoc ∧ ∀ z, gram (d z • V z) = identLoc) ∨
       ((∑ z, gram (d z • V z)) = identLoc ∧ ∀ z, gram (c z • U z) = identLoc)))
    (h : ∀ z, Realized a b (chain K (U z)) (chain H (V z)) (F z)) :
    Realized a b K H (∑ z, ((c z * d z)^2) • F z) := by
  choose r L R run val using h
  let T := Σ z, Fin (r z)
  let f := Fintype.equivFin T
  let g (z : Z) (i : Fin (r z)) := f ⟨z,i⟩
  let S := fun z => univ.image (g z)
  let l := fun t => c (f.symm t).1 • L (f.symm t).1 (f.symm t).2
  let u := fun t => d (f.symm t).1 • R (f.symm t).1 (f.symm t).2
  have all : univ.biUnion S = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨⟨z,i⟩,rfl⟩ := f.surjective t
    exact mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have dis (i j : Z) (e : i ≠ j) : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨v,_,rfl⟩ := mem_image.mp a
    obtain ⟨w,_,h⟩ := mem_image.mp b
    exact e (congrArg Sigma.fst (f.injective h)).symm
  refine ⟨_,l,u,?_,?_⟩
  · rw [← all]
    refine Fine.send (fun i => c i • U i) (fun i => d i • V i) S ok dis ?_
    intro i
    rw [chain_scale,chain_scale]
    apply graft (run i) (g i) _ (c i) (d i)
    · intro j
      dsimp only [l,g]; rw [Equiv.symm_apply_apply]
    · intro j
      dsimp only [u,g]; rw [Equiv.symm_apply_apply]
    · intro v w eq
      exact eq_of_heq (Sigma.mk.inj_iff.mp (f.injective eq)).2
  · rw [← Equiv.sum_comp f,← univ_sigma_univ,sum_sigma]
    apply sum_congr rfl
    intro i _
    rw [← val i,smul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [l,u]; rw [Equiv.symm_apply_apply,leaf_scale]

end Lockability.Instrument.Privacy

