import stages.Physical
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

abbrev Table (I O : Type) := I → I → Loc O

def outerTable (K : Op I O) : Table I O :=
  fun i j u v => (starRingEnd ℂ) (K i u) * K j v

def act [Fintype I] (F : Table I O) (M : Loc I) : Loc O :=
  fun u v => ∑ i, ∑ j, F i j u v * M i j

theorem table_single [Fintype I] (K : Op I O) :
    act (outerTable K) = singleCP K := rfl

theorem table_sum [Fintype I] (F : Z → Table I O) (s : Finset Z) (M : Loc I) :
    act (∑ i ∈ s, F i) M = ∑ i ∈ s, act (F i) M := by
  funext u v
  simp only [act,sum_apply,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]

theorem table_series [Fintype I] {F : Z → Table I O} {G : Table I O} (h : HasSum F G)
    (M : Loc I) : HasSum (fun i => act (F i) M) (act G M) := by
  let g : Table I O →+ Loc O := ⟨⟨fun X => act X M,by funext u v; simp [act]⟩,by
    intro X Y
    funext u v
    simp [act,add_mul,sum_add_distrib]⟩
  exact h.map g (by change Continuous (fun X : Table I O => act X M); unfold act; fun_prop)

def cells [DecidableEq I] (i j : I) : Loc I :=
  fun a b => if a=i ∧ b=j then 1 else 0

theorem read_cells [Fintype I] [DecidableEq I] (G : Table I O) (i j : I) :
    act G (cells i j) = G i j := by
  funext u v
  simp [act,cells,mul_ite,ite_and]

theorem table_of_series [Fintype I] [DecidableEq I]
    {F : Z → Table I O} {E : Loc I → Loc O}
    (h : ∀ M, HasSum (fun z => act (F z) M) (E M)) :
    ∃ G, HasSum F G ∧ act G = E := by
  let G : Table I O := fun i j => E (cells i j)
  have a : HasSum F G := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have b := h (cells i j)
    simp only [read_cells] at b
    simpa only [HasSum,sum_apply,G] using b
  exact ⟨G,a,funext fun M => (table_series a M).unique (h M)⟩

theorem scale_gram [Fintype O] (K : Op I O) (c : ℝ) :
    gram (c • K) = (c^2) • gram K := by
  funext i j
  simp only [gram,Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,map_mul,
    Complex.conj_ofReal,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem scale_outer (K : Op I O) (c : ℝ) :
    outerTable (c • K) = (c^2) • outerTable K := by
  funext i j u v
  simp only [outerTable,Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,map_mul,
    Complex.conj_ofReal]
  ring

theorem physical_total_cp [Fintype I] [DecidableEq I] [Fintype O]
    (P : Physical I O Z) {R : Type} {M : Loc (R × I)} (h : positiveJoint M) :
    positiveJoint (amplify P.total M) := by
  let F := fun t => ∑ i, outerTable (P.K t i)
  have b : ∀ X, HasSum (fun z => act (F z) X) (P.total X) := by
    intro X
    simp only [F,table_sum,table_single]
    exact P.adds X
  obtain ⟨G,a,g⟩ := table_of_series b
  obtain ⟨s,w,p,e⟩ := StageAudit.finite_reweight a
  let K := fun t i => Real.sqrt (w t) • P.K t i
  have eq (t : Z) : w t • F t = ∑ i, outerTable (K t i) := by
    simp only [K,scale_outer,Real.sq_sqrt (p t).le,F,smul_sum]
  have C : amplify P.total M = ∑ t ∈ s, amplify (krausOp (K t)) M := by
    rw [← g,← e]
    funext u v
    simp only [eq,amplify,table_sum,table_single,krausOp,sum_apply]
  rw [C]
  exact pos_sum_joint _ (fun i => kraus_cp (K i) h)

end Lockability.Instrument.Privacy

