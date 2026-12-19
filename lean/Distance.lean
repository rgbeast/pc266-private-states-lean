import OutputClosure
import Limits
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
variable {I : Type} [Fintype I] {e : ℕ}

def relabel (d : Fin e ≃ I) (M : Loc I) : Loc (Fin e) := fun i j => M (d i) (d j)

theorem trace_relabel (d : Fin e ≃ I) (M : Loc I) :
    traceR (relabel d M) = tr M := Equiv.sum_comp d (fun i => (M i i).re)

theorem spectral_near (d : Fin e ≃ I) (M N : Loc I) (ε : ℝ)
    (v : Fin e → ℝ) (h : IsSpectrum (relabel d M - relabel d N) v) :
    Near M N ε ↔ (∑ i, |v i|)/2 ≤ ε := by
  have b := distance_iff (fun _ : Unit => relabel d M) (fun _ => relabel d N)
    ε (fun _ => v) (fun _ => h)
  simp only [Fintype.sum_unique] at b
  rw [← b]
  constructor
  · rintro ⟨a,c,H,G,E,t⟩
    refine ⟨fun _ => relabel d (gram H),fun _ => relabel d (gram G),
      fun _ => ⟨a,fun i => H (d i),rfl⟩,fun _ => ⟨c,fun i => G (d i),rfl⟩,?_,?_⟩
    · intro _
      funext i j
      have l := congrFun (congrFun E (d i)) (d j)
      simp only [Pi.add_apply] at l
      simp only [Pi.sub_apply,relabel]
      rw [sub_eq_sub_iff_add_eq_add,add_comm (gram H _ _)]
      exact l
    · simpa only [Fintype.sum_unique,trace_relabel] using t
  · intro D
    obtain ⟨H,G,hH,hG,E,t⟩ := D
    obtain ⟨a,A,ha⟩ := hH ()
    obtain ⟨c,B,hb⟩ := hG ()
    let P : Op I (Fin a) := fun i => A (d.symm i)
    let Q : Op I (Fin c) := fun i => B (d.symm i)
    have hp : relabel d (gram P) = H () := by
      rw [ha]
      funext i j
      simp [P,relabel,gram]
    have hq : relabel d (gram Q) = G () := by
      rw [hb]
      funext i j
      simp [Q,relabel,gram]
    refine ⟨a,c,P,Q,?_,?_⟩
    · funext i j
      have l := E ()
      rw [← hp,← hq,sub_eq_sub_iff_add_eq_add,add_comm (relabel d (gram P))] at l
      simpa only [Pi.add_apply,relabel,Equiv.apply_symm_apply] using
        congrFun (congrFun l (d.symm i)) (d.symm j)
    · rw [← trace_relabel d,← trace_relabel d (gram Q),hp,hq]
      simpa only [Fintype.sum_unique] using t

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.spectral_near

namespace Lockability.Instrument.Privacy

theorem gram_hermitian {I : Type} {e : ℕ} (d : Fin e ≃ I)
    {M : Loc I} (h : positiveJoint M) : herm (relabel d M) := by
  obtain ⟨a,K,rfl⟩ := h
  exact herm_gram (fun i => K (d i))

theorem near_eigenvalues {m p e : ℕ} (d : Fin e ≃ Joint m p)
    {M N : Loc (Joint m p)} (h : Valid M) (g : Valid N) (ε : ℝ) :
    Near M N ε ↔
      (∑ i, |Matrix.IsHermitian.eigenvalues
        (A := ((relabel d M - relabel d N : Loc (Fin e)) : Sq e))
        (herm_sub (gram_hermitian d h.1) (gram_hermitian d g.1)) i|)/2 ≤ ε :=
  spectral_near d M N ε _ (canonical_spectrum _ _)

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.near_eigenvalues
