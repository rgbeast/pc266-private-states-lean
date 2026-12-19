import stages.Connection
noncomputable section
open Finset Filter
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {I O A B X Y D E Z : Type} {r m p q : ℕ}

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {a : I → A} {b : I → B}

theorem uniform_keep {P : Physical I (ShieldOut m p q) Z}
    (h : PhysicalSequence a b P) {δ : ℝ} (hd : 0 < δ) :
    ∃ (r : ℕ) (L : Fin r → Final A m p) (R : Fin r → Final B m q),
      Fine L R (wire _) (wire _) univ ∧
      ∀ (e : ℕ) (S : Op I (Fin e)), tr (gram S) = 1 →
      Near (keepMap a b L R (gram S)) (P.total (gram S)) δ := by
  obtain ⟨T,J,C,d,_,g,t⟩ := h
  obtain ⟨n,H⟩ := t δ hd
  obtain ⟨r,L,R,w,y⟩ := finite_rounds_compile (d n)
  obtain ⟨_,u⟩ := g n
  have eq : (J n).total = (C n).total := groups_total u
  refine ⟨r,L,R,w,fun e S trS => ?_⟩
  rw [← y,eq]
  have v := (physical_valid (C n) (M := gram S) ⟨_,_,rfl⟩ trS).1
  have z := (physical_valid P (M := gram S) ⟨_,_,rfl⟩ trS).1
  have res := stabilized_total ((state_stabilized _ _ _).mp (H n le_rfl)) S v z
  rw [trS,mul_one] at res
  exact res

-- Upper envelope on totals. Retain both local shields in every finite run.
def Available (a : I → A) (b : I → B) (m p q : ℕ)
    (C : Loc I → Loc (ShieldOut m p q)) :=
  (∃ (r : ℕ) (L : Fin r → Final A m p) (R : Fin r → Final B m q),
     Run L R (wire _) (wire _) univ ∧ C = keepMap a b L R) ∨
  (∃ (Z : Type) (P : Physical I (ShieldOut m p q) Z), PhysicalSequence a b P ∧ C = P.total)

def StateLimit (a : I → A) (b : I → B) (m p q : ℕ)
    (C : Loc I → Loc (ShieldOut m p q)) :=
  ∃ (Z : Type) (P : Physical I (ShieldOut m p q) Z)
    (J : ℕ → Physical I (ShieldOut m p q) Z),
    C = P.total ∧ (∀ n, Available a b m p q (J n).total) ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, StateTest (J n) P δ

variable {e : ℕ} {S : Op I (Fin e)} {C : Loc I → Loc (ShieldOut m p q)}
theorem available_inclusion
    (norm : ∀ E, TreeChannel a b m (sizePair p q) E → Valid (E (gram S)))
    (g : Available a b m p q C) :
    Valid (C (gram S)) ∧ linkedClass S (TreeChannel a b m (sizePair p q)) C := by
  rcases g with ⟨r,L,R,h,rfl⟩|⟨T,P,h,rfl⟩
  · exact ⟨norm _ (.keep h),.inl (.keep h)⟩
  · exact ⟨sequence_valid h S norm,.inr (fine_linked (sequence_finite h S norm))⟩

theorem operational_inclusion
    (norm : ∀ E, TreeChannel a b m (sizePair p q) E → Valid (E (gram S)))
    (g : Available a b m p q C ∨ StateLimit a b m p q C) :
    levels S (linkedClass S (TreeChannel a b m (sizePair p q))) 1 C := by
  rcases g with u|⟨T,P,J,rfl,h,t⟩
  · exact levels_finite (available_inclusion norm u).1 (available_inclusion norm u).2 1
  have v := (available_inclusion norm (h 0)).1
  have trS := congrArg Complex.re (physical_tp (J 0) (gram S))
  simp only [ctrace,Complex.re_sum] at trS
  refine ⟨physical_valid P ⟨_,S,rfl⟩ (trS.symm.trans v.2),T,P.record,rfl,
    fun n => (J n).record,fun n => (available_inclusion norm (h n)).2,?_⟩
  intro δ hd
  obtain ⟨N,u⟩ := t δ hd
  exact ⟨N,fun n hn => (state_stabilized _ _ _).mp (u n hn)⟩

inductive Produced (a : I → A) (b : I → B) (m : ℕ) (S : Op I (Fin e)) :
    (d : ℕ) → Loc (Joint m d) → Prop where
  | output {p q : ℕ} {C : Loc I → Loc (ShieldOut m p q)}
      (h : Available a b m p q C ∨ StateLimit a b m p q C) :
      Produced a b m S (sizePair p q) (C (gram S))

end Lockability.Instrument.Privacy

