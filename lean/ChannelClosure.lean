import Instruments
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {I T : Type} [Fintype I] {m p e : ℕ}
  {F : Family} {n : ℕ}

def AtLimit (P : Op I (Fin e)) (finite : (Loc I → Loc (Joint m p)) → Prop)
    (E : Loc I → Loc (Joint m p)) :=
  Valid (E (gram P)) ∧ ∃ (S : Type) (B : RecordMap I (Joint m p) S),
    E = B.total ∧ QCLimit finite B

theorem linked_atLimit {P : Op I (Fin e)} {finite : (Loc I → Loc (Joint m p)) → Prop}
    {link : ∀ {S T : Type}, RecordMap I (Joint m p) S → RecordMap I (Joint m p) T → Prop}
    {B : RecordMap I (Joint m p) T} (v : Valid (B.total (gram P)))
    (h : LinkedLimit finite @link B) : AtLimit P finite B.total :=
  ⟨v,T,B,rfl,linked_limit h⟩

theorem finite_atLimit {P : Op I (Fin e)} {finite : (Loc I → Loc (Joint m p)) → Prop}
    {E : Loc I → Loc (Joint m p)} (v : Valid (E (gram P))) (h : finite E) :
    AtLimit P finite E := by
  let A : RecordMap I (Joint m p) Unit := ⟨fun _ => E,E,fun X => by
    simpa only [Fintype.sum_unique] using hasSum_fintype (fun _ : Unit => E X)⟩
  refine ⟨v,Unit,A,rfl,fun _ => A,fun _ => h,fun δ hd => ⟨0,fun _ _ => ?_⟩⟩
  intro r a d b Q s _
  apply spectral_self
  rw [tr_gram]
  exact mul_nonneg hd.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem channel_inclusion {P : Op I (Fin e)} {finite : (Loc I → Loc (Joint m p)) → Prop}
    (base : ∀ E, finite E → E (gram P) ∈ closure F n m p)
    {E : Loc I → Loc (Joint m p)} (h : AtLimit P finite E) :
    E (gram P) ∈ closure F n m p := by
  obtain ⟨v,T,B,rfl,C,g,c⟩ := h
  refine ⟨v,fun ε he => ?_⟩
  let t := tr (gram P)
  let δ := (ε/2) / (|t|+1)
  have a : 0 < |t|+1 := by positivity
  have hd : 0 < δ := div_pos (half_pos he) a
  obtain ⟨N,H⟩ := c δ hd
  have w := base _ (g N)
  obtain ⟨M,b,u,d⟩ := w.2 (ε/2) (half_pos he)
  have z := stabilized_total (H N le_rfl) P w.1.1 v.1
  have D : δ * t ≤ ε/2 := calc
    _ ≤ δ * (|t|+1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self t]) hd.le
    _ = ε/2 := div_mul_cancel₀ _ a.ne'
  obtain ⟨_,_,U,V,e',j⟩ := triangle d z
  refine ⟨M,b,u,_,_,U,V,e',?_⟩
  change _ ≤ 2*(ε/2+δ*t) at j
  linarith

theorem closure_member {M : Loc (Joint m p)} (b : M ∈ F n m p) (v : Valid M) :
    M ∈ closure F n m p := ⟨v,fun _ h => ⟨M,b,v,refl M h.le⟩⟩



def levels (P : Op I (Fin e)) (finite : (Loc I → Loc (Joint m p)) → Prop) :
    ℕ → (Loc I → Loc (Joint m p)) → Prop
  | 0 => finite
  | j+1 => AtLimit P (levels P finite j)

theorem levels_inclusion {P : Op I (Fin e)} {finite : (Loc I → Loc (Joint m p)) → Prop}
    (base : ∀ E, finite E → E (gram P) ∈ closure F n m p)
    (j : ℕ) : ∀ E, levels P finite j E → E (gram P) ∈ closure F n m p := by
  induction j with
  | zero => exact base
  | succ j ih => exact fun _ h => channel_inclusion ih h

theorem levels_finite {P : Op I (Fin e)} {finite : (Loc I → Loc (Joint m p)) → Prop}
    {E : Loc I → Loc (Joint m p)} (v : Valid (E (gram P))) (h : finite E)
    (j : ℕ) : levels P finite j E := by
  induction j with
  | zero => exact h
  | succ j ih => exact finite_atLimit v ih

def evaluated (P : Op I (Fin e)) (finite : (Loc I → Loc (Joint m p)) → Prop)
    (j : ℕ) : Set (Loc (Joint m p)) :=
  fun M => ∃ E, levels P finite j E ∧ E (gram P) = M

end Lockability.Instrument.Privacy

