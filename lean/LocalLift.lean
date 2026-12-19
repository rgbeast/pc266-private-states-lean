import Reverse
noncomputable section
open Finset
namespace Lockability.Instrument.Privacy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {A B X Y : Type} {r m p q e k n : ℕ} {xs : List (Step (2*k))}

def saveLeft (e : ℕ) (t : Fin r) (L : Final A m p) : Final A m (leftSize r p e) :=
  fun a z =>
    let b := (leftPair r p e).symm z.2
    if b.1 = t then Sum.elim (fun i => L a (z.1,i)) (fun _ => 0) b.2 else 0

def saveRight (R : Final B m q) : Final B m (rightSize q) :=
  fun a z => Sum.elim (fun j => R a (z.1,j)) (fun _ => 0) ((rightPair q).symm z.2)

theorem saveLeft_gram (e : ℕ) (t : Fin r) (L : Final A m p) :
    gram (saveLeft e t L) = gram L := by
  funext a b
  simp only [gram,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (leftPair r p e),Fintype.sum_prod_type]
  simp [saveLeft,Fintype.sum_sum_type,apply_ite,ite_mul,mul_ite]

theorem saveRight_gram (R : Final B m q) : gram (saveRight R) = gram R := by
  funext a b
  simp only [gram,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (rightPair q)]
  simp [saveRight,Fintype.sum_sum_type]

theorem saveLeft_chain [Fintype X] (e : ℕ) (t : Fin r) (K : Op A X) (L : Final X m p) :
    saveLeft e t (chain K L) = chain K (saveLeft e t L) := by
  funext a z
  rcases z with ⟨x,u⟩
  obtain ⟨⟨s,i⟩,rfl⟩ := (leftPair r p e).surjective u
  cases i <;> by_cases h : s = t <;> simp [saveLeft,chain,h]

theorem saveRight_chain [Fintype Y] (H : Op B Y) (R : Final Y m q) :
    saveRight (chain H R) = chain H (saveRight R) := by
  funext a z
  rcases z with ⟨x,u⟩
  obtain ⟨i,rfl⟩ := (rightPair q).surjective u
  cases i <;> simp [saveRight,chain]

theorem save_run [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {L : Fin r → Final A m p} {R : Fin r → Final B m q}
    {K : Op A X} {H : Op B Y} {S : Finset (Fin r)}
    (e : ℕ) (g : Run L R K H S) :
    Run (fun t => saveLeft e t (L t)) (fun t => saveRight (R t)) K H S := by
  induction g with
  | finish t U V hu hv el er =>
    exact Run.finish t (saveLeft e t U) (saveRight V)
      ((saveLeft_gram _ _ _).trans hu) ((saveRight_gram _).trans hv)
      (by rw [el,saveLeft_chain]) (by rw [er,saveRight_chain])
  | left J G h _ _ d a b => exact Run.left J G h a b d
  | right J G h _ _ d a b => exact Run.right J G h a b d

def save (e : ℕ) (P : Protocol xs n r m) : Protocol xs n r m where
  p := leftSize r P.p e
  q := rightSize P.q
  L t := saveLeft e t (P.L t)
  R t := saveRight (P.R t)
  run := save_run e P.run

theorem save_packed (P : Protocol xs n r m) (S : Purification xs n e) :
    packed (result (save e P) S) = coherent (pad (result P S)) := by
  funext z b
  rcases z with ⟨o,i⟩
  obtain ⟨⟨t,u,v⟩,rfl⟩ := (bundle r P.p P.q e).surjective i
  obtain ⟨⟨s,a⟩,rfl⟩ := (pair r e).surjective b
  simp only [coherent,Equiv.symm_apply_apply,packed]
  cases u <;> cases v <;> by_cases h : t = s <;>
    simp [bundle,save,result,amp,coeff,saveLeft,saveRight,pad,h]

theorem protocol_reverse (P : Protocol xs n r m) (S : Purification xs n e)
    (hm : 0 < (m:ℝ)) {ε : ℝ} (he : 0 ≤ ε) (g : Secret (result P S) ε) :
    Pass (gram (packed (result (save e P) S))) (Real.sqrt (2*ε)) := by
  rw [save_packed]
  exact secret_to_private _ hm he g

end Lockability.Instrument.Privacy
#print axioms Lockability.Instrument.Privacy.protocol_reverse
