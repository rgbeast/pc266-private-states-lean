import stages.Coordinates
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

theorem shrink_pair {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [Nonempty Z] {x : Z → M} {y : Z → N} {u : M} {v : N}
    (h : HasSum x u) (g : HasSum y v) :
    ∃ (s : Finset Z) (w : Z → ℝ), (∀ z ∈ s, 0 < w z) ∧ s.Nonempty ∧
      (∑ z ∈ s, w z • x z) = u ∧ (∑ z ∈ s, w z • y z) = v := by
  classical
  let j : Z := Classical.choice inferInstance
  have ab := h.prod_mk g
  have tag := hasSum_ite_eq j (1:ℝ)
  have full := ab.prod_mk tag
  have W := StageAudit.bounded_reweight (V := (M × N) × ℝ) (I := Z) (x := fun z => ((x z,y z),if z = j then 1 else 0)) (y := ((u,v),1)) full
  obtain ⟨s,w,_,p,e⟩ := W
  have a := congrArg (fun x => x.1.1) e
  have b := congrArg (fun x => x.1.2) e
  have d := congrArg Prod.snd e
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd] at a b d
  have ne : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at d
    exact zero_ne_one d
  exact ⟨s,w,p,ne,a,b⟩

variable [Fintype I] [Fintype O] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype D] [Fintype E]

def Sender (U : Z → Op X D) (V : Z → Op Y E) :=
  (HasSum (fun z => gram (U z)) identLoc ∧ ∀ z, gram (V z) = identLoc) ∨
  (HasSum (fun z => gram (V z)) identLoc ∧ ∀ z, gram (U z) = identLoc)

omit [Fintype Y] [DecidableEq Y] [Fintype E] [Fintype D] in
theorem shrink_effect [Nonempty Z] {U : Z → Loc X} {F : Z → Table I O} {G : Table I O}
    (h : HasSum (fun z => U z) identLoc) (g : HasSum F G) :
    ∃ (s : Finset Z) (c : Z → ℝ), s.Nonempty ∧
      (∑ z : s, (c z ^ 2) • U z) = identLoc ∧
      (∑ z : s, (c z ^ 2) • F z) = G := by
  let l : Loc X →+ (X × X → ℂ) := ⟨⟨fun M i => M i.1 i.2,rfl⟩,fun _ _ => rfl⟩
  let r : Table I O →+ (I × I × O × O → ℂ) :=
    ⟨⟨fun M i => M i.1 i.2.1 i.2.2.1 i.2.2.2,rfl⟩,fun _ _ => rfl⟩
  have hl : Continuous l := by
    change Continuous (fun (M : Loc X) (i : X × X) => M i.1 i.2)
    fun_prop
  have hr : Continuous r := by
    change Continuous (fun (M : Table I O) (i : I × I × O × O) => M i.1 i.2.1 i.2.2.1 i.2.2.2)
    fun_prop
  obtain ⟨s,w,p,ne,a',b'⟩ := shrink_pair (h.map l hl) (g.map r hr)
  have a : (∑ z ∈ s, w z • U z) = identLoc := by
    funext i j
    have t := congrFun a' (i,j)
    simp only [sum_apply,Pi.smul_apply] at t ⊢
    exact t
  have b : (∑ z ∈ s, w z • F z) = G := by
    funext i j u v
    have t := congrFun b' (i,j,u,v)
    simp only [sum_apply,Pi.smul_apply] at t ⊢
    exact t
  have val (z : s) : Real.sqrt (w z) ^ 2 = w z := Real.sq_sqrt (p z z.property).le
  refine ⟨s,fun z => Real.sqrt (w z),ne,?_,?_⟩
  · simp only [val]
    exact (sum_attach s (fun z => w z • U z)).trans a
  · simp only [val]
    exact (sum_attach s (fun z => w z • F z)).trans b

omit [Fintype Y] [DecidableEq Y] [Fintype E] in
theorem shrink_one [Nonempty Z] {U : Z → Op X D} {F : Z → Table I O} {G : Table I O}
    (h : HasSum (fun z => gram (U z)) identLoc) (g : HasSum F G) :
    ∃ (s : Finset Z) (c : Z → ℝ), s.Nonempty ∧
      (∑ z : s, gram (c z • U z)) = identLoc ∧
      (∑ z : s, (c z ^ 2) • F z) = G := by
  obtain ⟨s,c,n,u,e⟩ := shrink_effect h g
  exact ⟨s,c,n,by simpa only [scale_gram] using u,e⟩

theorem shrink_node [Nonempty Z] {U : Z → Op X D} {V : Z → Op Y E}
    {F : Z → Table I O} {G : Table I O} (h : Sender U V) (g : HasSum F G) :
    ∃ (s : Finset Z) (c d : Z → ℝ), s.Nonempty ∧
      (((∑ z : s, gram (c z • U z)) = identLoc ∧ ∀ z : s, gram (d z • V z) = identLoc) ∨
       ((∑ z : s, gram (d z • V z)) = identLoc ∧ ∀ z : s, gram (c z • U z) = identLoc)) ∧
      (∑ z : s, ((c z * d z)^2) • F z) = G := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨s,c,n,u,e⟩ := shrink_one a g
    exact ⟨s,c,fun _ => 1,n,.inl ⟨u,fun i => by simpa only [one_smul] using b i⟩,
      by simpa only [mul_one] using e⟩
  · obtain ⟨s,c,n,u,e⟩ := shrink_one a g
    exact ⟨s,fun _ => 1,c,n,.inr ⟨u,fun i => by simpa only [one_smul] using b i⟩,
      by simpa only [one_mul] using e⟩

end Lockability.Instrument.Privacy

