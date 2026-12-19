import Marginal
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

theorem cut_close {r e f : ℕ} {T : Type} [Fintype T] (b : Fin r × Fin e ≃ Fin f)
    (i : Fin r) {A B : T → Loc (Fin f)} {ε : ℝ} (g : spectralClose A B ε) :
    spectralClose (fun t => cut b i (A t)) (fun t => cut b i (B t)) ε := by
  obtain ⟨H,G,hp,gp,eq,c⟩ := spectral_close g
  apply close_spectral
  refine ⟨fun t => cut b i (H t),fun t => cut b i (G t),
    fun t => cut_positive b i (hp t),fun t => cut_positive b i (gp t),?_,?_⟩
  · intro t
    exact congrArg (cut b i) (eq t)
  · have h (X : Loc (Fin f)) (p : positiveOp X) : traceR (cut b i X) ≤ traceR X := by
      rw [← cut_trace b X]
      exact single_le_sum (f := fun j => traceR (cut b j X))
        (fun j _ => sum_nonneg fun z _ => diag_pos (cut_positive b j p) z) (mem_univ i)
    exact le_trans (add_le_add (sum_le_sum fun t _ => h _ (hp t))
      (sum_le_sum fun t _ => h _ (gp t))) c

variable {I O T S : Type}

-- The upper bound only needs summability. No positivity of individual
-- branches is used here. Physical QC instruments are a special case.
structure RecordMap (I O T : Type) where
  branch : T → Loc I → Loc O
  total : Loc I → Loc O
  adds : ∀ X, HasSum (fun t => branch t X) (total X)

def Groups (A : RecordMap I O S) (B : RecordMap I O T) (f : S → T) :=
  ∀ X t, HasSum (fun i : {s // f s = t} => A.branch i X) (B.branch t X)

theorem groups_total {A : RecordMap I O S} {B : RecordMap I O T} {f : S → T}
    (h : Groups A B f) : A.total = B.total := by
  funext X
  have a := (Equiv.sigmaFiberEquiv f).hasSum_iff.mpr (A.adds X)
  exact (a.sigma (g := fun t => B.branch t X) (h X)).unique (B.adds X)

def amplify {R : Type} (E : Loc I → Loc O) (X : Loc (R × I)) : Loc (R × O) :=
  fun i j => E (fun u v => X (i.1,u) (j.1,v)) i.2 j.2

-- Homogeneous tests on a reference of input dimension. The spectral
-- comparison is the sum of the block trace norms divided by two.
def Stabilized [Fintype I] (A B : RecordMap I O T) (δ : ℝ) :=
  ∀ (r e d : ℕ) (b : Fin d ≃ Fin r × O) (P : Op (Fin r × I) (Fin e))
    (s : Finset T), r = max 1 (Fintype.card I) →
    spectralClose
      (fun t : s => relabel b (amplify (A.branch t) (gram P)))
      (fun t : s => relabel b (amplify (B.branch t) (gram P)))
      (δ * tr (gram P))

theorem summed_relabel {d : ℕ} (b : Fin d ≃ O) (A : RecordMap I O T) (X : Loc I) :
    HasSum (fun t => relabel b (A.branch t X)) (relabel b (A.total X)) := by
  let g : Loc O →+ Loc (Fin d) := ⟨⟨relabel b,rfl⟩,fun _ _ => rfl⟩
  have c : Continuous g := by
    change Continuous (relabel b)
    unfold relabel
    fun_prop
  exact (A.adds X).map g c

theorem stabilized_total [Fintype I] [Fintype O] {δ : ℝ}
    {A B : RecordMap I O T} (h : Stabilized A B δ)
    {e : ℕ} (P : Op I (Fin e))
    (p : positiveJoint (A.total (gram P))) (q : positiveJoint (B.total (gram P))) :
    Near (A.total (gram P)) (B.total (gram P)) (δ * tr (gram P)) := by
  let b := (Fintype.equivFin O).symm
  let r := max 1 (Fintype.card I)
  let i : Fin r := ⟨0,le_max_left _ _⟩
  let d := Fintype.card O
  let w := pair r d
  let c := w.symm.trans (Equiv.prodCongr (Equiv.refl _) b)
  let Q : Op (Fin r × I) (Fin e) := fun x z => if x.1 = i then P x.2 z else 0
  have t : tr (gram Q) = tr (gram P) := by
    rw [tr_gram,tr_gram,Fintype.sum_prod_type,sum_eq_single i]
    · simp [Q]
    · intro j _ hj
      simp [Q,hj,norm2]
    · simp
  have slice (E : Loc I → Loc O) :
      cut w i (relabel c (amplify E (gram Q))) = relabel b (E (gram P)) := by
    funext x y
    simp [cut,relabel,c,amplify,gram,Q]
    rfl
  apply erase_record b p q (summed_relabel b A _) (summed_relabel b B _)
  intro s
  have v := cut_close w i (h r e _ c Q s rfl)
  simpa only [slice,t] using v

def QCConverges [Fintype I] (A : ℕ → RecordMap I O T) (B : RecordMap I O T) :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, Stabilized (A n) B δ

-- The linking relation is arbitrary because the upper bound holds even
-- when the finite trees are allowed to change independently.
def LinkedLimit [Fintype I] (finite : (Loc I → Loc O) → Prop)
    (link : ∀ {S T : Type}, RecordMap I O S → RecordMap I O T → Prop)
    (B : RecordMap I O T) :=
  ∃ (D : ℕ → Type) (A : ∀ n, RecordMap I O (D n)) (C : ℕ → RecordMap I O T),
    (∀ n, finite (A n).total) ∧ (∀ n, link (A n) (A (n+1))) ∧
    (∀ n, ∃ f, Groups (A n) (C n) f) ∧ QCConverges C B

def QCLimit [Fintype I] (finite : (Loc I → Loc O) → Prop) (B : RecordMap I O T) :=
  ∃ C : ℕ → RecordMap I O T, (∀ n, finite (C n).total) ∧ QCConverges C B

theorem linked_limit [Fintype I] {finite : (Loc I → Loc O) → Prop}
    {link : ∀ {S T : Type}, RecordMap I O S → RecordMap I O T → Prop}
    {B : RecordMap I O T} (h : LinkedLimit finite @link B) : QCLimit finite B := by
  obtain ⟨D,A,C,H,_,g,c⟩ := h
  refine ⟨C,fun n => ?_,c⟩
  obtain ⟨_,f⟩ := g n
  rw [← groups_total f]
  exact H n

end Lockability.Instrument.Privacy

