import Residual
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
variable {r m p q e k n : ℕ} {xs : List (Step (2*k))}

theorem bell_private (W : Output r m p q e) (hm : 0 < (m:ℝ))
    (h : fidelity W = 1) : Pass (gram (packed W)) 0 := by
  let U : Control m (sizePair p q) := fun _ => wire _
  have id : rotate U (packed W) = packed W := by
    funext z a
    rcases z with ⟨o,i⟩
    rw [rotate_apply]
    simp [U,wire,identLoc,mul_ite]
  have E : back (liftU U) (gram (packed W)) = gram (packed W) :=
    (chain_gram _ _).symm.trans (congrArg gram id)
  have hn : 0 < m := by exact_mod_cast hm
  let x : Fin m := ⟨0,hn⟩
  let S : Loc (Fin (sizePair p q)) := fun i j =>
    (m:ℂ) * gram (packed W) (diag x,i) (diag x,j)
  have hp : positiveOp S := by
    let K : Op (Fin (sizePair p q)) (Fin m × Fin (sizePair r e)) :=
      fun i a => packed W (diag x,i) a.2
    have B : S = gram K := by
      funext i j
      simp [K,S,gram,Fintype.sum_prod_type]
    rw [B]
    exact gram_positive K
  have eq (o : Key m) (i : Fin (sizePair p q)) (a : Fin (sizePair r e)) :
      packed W (o,i) a =
        if o.2.1 = o.2.2 then packed W (diag x,i) a else 0 := by
    exact exact_amp W hm h (_,o.2) x _ _ _
  have B (o v : Key m) (i j : Fin (sizePair p q)) :
      gram (packed W) (o,i) (v,j) =
      if o.2.1 = o.2.2 ∧ v.2.1 = v.2.2 then S i j / (m:ℂ) else 0 := by
    have ne : (m:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    by_cases a : o.2.1 = o.2.2
    · by_cases b : v.2.1 = v.2.2
      · simp only [gram,eq o,eq v,a,b,and_self,if_true]
        exact (mul_div_cancel_left₀ _ ne).symm
      · simp [gram,eq v,b]
    · simp [gram,eq o,a]
  have t := packed_normal W
  rw [tr,Fintype.sum_prod_type] at t
  conv at t => enter [1,2,o,2,i]; rw [B]
  rw [sum_comm] at t
  have D (i : Fin (sizePair p q)) :
      (∑ o : Key m, (if o.2.1 = o.2.2 ∧ o.2.1 = o.2.2 then S i i / (m:ℂ) else 0).re)
        = (S i i).re := by
    simp [Key,Outcomes,Fintype.sum_prod_type,apply_ite]
    field_simp
  simp only [D] at t
  exact ⟨U,_,fun _ => wire_gram,⟨⟨_,packed W,rfl⟩,packed_normal W,S,hp,t,
    by rw [E]; exact B⟩,refl _ le_rfl⟩

end Lockability.Instrument.Privacy

namespace Lockability.Instrument.Privacy
variable {k n m r p q : ℕ} {xs : List (Step (2*k))}
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

-- Use a specific purification for the upper bound. The decoder works on all.
inductive WithFlag (xs : List (Step (2*k))) (n m : ℕ) :
    (d : ℕ) → Loc (Joint m d) → Prop where
  | output {r p q : ℕ} (L : Fin r → Final (FlagAlice xs n) m p)
      (B : Fin r → Final (FlagBob xs n) m q)
      (run : Run L B (wire _) (wire _) univ)
      (W : Output r m p q (Fintype.card (Fin n → Seed xs)))
      (impl : Implements L B (seedSource xs n) W) :
      WithFlag xs n m (sizePair p q) (gram (packed W))
  | discard {r p q s l : ℕ} (L : Fin r → Final (FlagAlice xs n) m p)
      (B : Fin r → Final (FlagBob xs n) m q)
      (run : Run L B (wire _) (wire _) univ)
      (W : Output r m p q (Fintype.card (Fin n → Seed xs)))
      (impl : Implements L B (seedSource xs n) W)
      (J : Fin r → Split p q s l) (h : ∀ t, gram (J t) = identLoc) :
      WithFlag xs n m (sizePair s 1) (gram (packed (move W J h)))

def initial (xs : List (Step (2*k))) : Family :=
  fun n m p M => WithFlag xs n m p M

theorem lower (xs : List (Step (2*k))) : Rate (initial xs) (k*Real.log 2) := by
  intro s hs ε he
  refine ⟨1,fun n _ => ?_⟩
  let S := seedSource xs n
  let W := runResult S
  have E := flagged_exact S
  have P := bell_private W (size_pos k n) E.2.1
  obtain ⟨U,N,h,g,d⟩ := P
  refine ⟨size k n,_,size_pos k n,?_,gram (packed W),
    WithFlag.output _ _ (repeated_run xs n) W E.1,
    ⟨⟨_,_,rfl⟩,packed_normal W⟩,U,N,h,g,?_⟩
  · rw [size_rate]
    exact mul_le_mul_of_nonneg_left hs.le (by positivity)
  · simpa only [zero_add] using triangle d (refl N he.le)

theorem flag_size {d : ℕ} {M : Loc (Joint m d)}
    (hm : 0 < (m:ℝ)) (b : WithFlag xs n m d M) (g : Secure M (1/2)) :
    (m:ℝ) ≤ 4 * Fintype.card (Words k n) := by
  cases b with
  | output L B _ W hw =>
    exact size_bound W (output_factors L B W hw) hm
      (reveal (pair _ _) W _ (packed_eve W) (g _ _ rfl (packed_normal W)))
  | discard L B _ W hw J h =>
    let Y := move W J h
    exact size_bound W (output_factors L B W hw) hm
      (drop_secret (pair _ _) W Y (move_eve W J h)
        (reveal (pair _ _) Y _ (packed_eve Y) (g _ _ rfl (packed_normal Y))))

theorem upper {R : ℝ} (h : Rate (closure (initial xs)) R) : R ≤ k*Real.log 2 := by
  by_contra! hR
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  obtain ⟨N,H⟩ := measured_inclusion _ _ h s hsR (1/2) (by norm_num)
  obtain ⟨l,hl⟩ := exists_nat_gt (Real.log 4 / (s-k*Real.log 2))
  let n := max l N
  have big : Real.log 4 < n * (s-k*Real.log 2) :=
    (div_lt_iff (sub_pos.mpr hs)).mp
      (hl.trans_le (by exact_mod_cast (show l ≤ n from le_max_left _ _)))
  obtain ⟨m,p,hm,hr,M,b,_,g⟩ := H n (le_max_right _ _)
  have bound := Real.log_le_log hm (flag_size hm (show WithFlag xs n m p M from b) g)
  have card : (Fintype.card (Words k n) : ℝ) = (2^k : ℝ)^n := by
    simp [Words,Fintype.card_fun,col_card,qdim]
  rw [card,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at bound
  nlinarith

def capacity (F : Family) := sSup (insert 0 {R | Rate F R})

theorem initial_capacity (xs : List (Step (2*k))) :
    capacity (closure (initial xs)) = k*Real.log 2 := by
  have H : ∀ x ∈ insert (0:ℝ) {R | Rate (closure (initial xs)) R}, x ≤ k * Real.log 2 := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    · exact upper (xs := xs) h
  exact le_antisymm (csSup_le (Set.insert_nonempty _ _) H)
    (le_csSup ⟨_,H⟩ (Set.mem_insert_of_mem _ ((closure_rate _ _).mpr (lower xs))))

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.initial_capacity
