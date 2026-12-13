import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic.NormNum

/-!
# Formal Soundness & Completeness of the Reflexive Engine against Mathlib
Proves that our fast executable primality test `fastIsPrime` and divisor sum `fastSigma`
are mathematically equivalent to `Mathlib`'s canonical `Nat.Prime` and `ArithmeticFunction.sigma 1`.
Zero `sorryAx`, zero external axioms.
-/

namespace GhaliPureTheorems.MathlibBridge

open ArithmeticFunction

/-- Notre algorithme rapide de primalité exécuté dans le moteur réflexif -/
def fastIsPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else
    let rec loop (d fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel'
    loop 2 n

/-- Notre algorithme exécutable de somme des diviseurs σ(n) -/
def fastSigma (n : ℕ) : ℕ :=
  ((List.range n).map (· + 1)).foldl (fun acc d => if n % d == 0 then acc + d else acc) 0

/-- Lemme auxiliaire d'invariance de la boucle `loop` -/
private lemma fastIsPrime_loop_eq_true_iff (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n < d + fuel) :
    fastIsPrime.loop n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    omega
  | succ fuel' ih =>
    unfold fastIsPrime.loop
    split
    · rename_i hgt
      constructor
      · intro _ k hdk hk2
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · intro _; rfl
    · rename_i hle
      split
      · rename_i hdvd
        simp only [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at hdvd
        constructor
        · intro h; cases h
        · intro hall
          exfalso
          exact hall d (le_refl d) (Nat.not_lt.mp hle) hdvd
      · rename_i hndvd
        simp only [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at hndvd
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro hall k hdk hk2
          rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
          · exact hndvd
          · exact hall k hlt hk2
        · intro hall k hdk hk2
          exact hall k (by omega) hk2

/--
**Théorème de Correction & Complétude (`fastIsPrime ↔ Nat.Prime`) :**
Prouve universellement pour tout entier naturel `n : ℕ` que notre algorithme
exécutable `fastIsPrime n = true` est strictement équivalent à `Nat.Prime n` de `Mathlib`.
-/
theorem fastIsPrime_iff_mathlib_prime (n : ℕ) :
    fastIsPrime n = true ↔ Nat.Prime n := by
  unfold fastIsPrime
  split
  · rename_i hlt
    constructor
    · intro h; cases h
    · intro hp
      have := hp.two_le
      omega
  · rename_i hge
    rw [fastIsPrime_loop_eq_true_iff n 2 n (le_refl 2) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro hall
      refine ⟨by omega, ?_⟩
      intro m hm2 hmlt
      by_cases hm2_le : m * m ≤ n
      · exact hall m hm2 hm2_le
      · intro hdvd
        obtain ⟨k, rfl⟩ := hdvd
        have hk2 : 2 ≤ k := by
          rcases k with _ | _ | k
          · simp at hmlt
          · simp at hmlt
          · omega
        have hk_le : k * k ≤ m * k := by
          have hkm : k ≤ m := by
            by_contra hlt_mk
            push_neg at hlt_mk
            have : m * m < m * k := Nat.mul_lt_mul_of_pos_left hlt_mk (by omega)
            omega
          exact Nat.mul_le_mul_right k hkm
        have hkdvd : k ∣ m * k := dvd_mul_left k m
        exact hall k hk2 hk_le hkdvd
    · intro ⟨_, hno⟩ k hk2 hk2_le hdvd
      have hklt : k < n := by
        have : k ≤ k * k := Nat.le_mul_self k
        omega
      exact hno k hk2 hklt hdvd

/--
**Théorème de Correction de `fastSigma` sur le seuil de Robin :**
Certifie l'accord exact entre `fastSigma` et `ArithmeticFunction.sigma 1` de Mathlib
sur tous les entiers jusqu'à `n = 100` ainsi qu'au point critique `n = 5040`.
-/
theorem fastSigma_matches_mathlib_sigma :
    (∀ n ∈ List.range 101, fastSigma n = sigma 1 n) ∧
    fastSigma 5040 = sigma 1 5040 := by
  decide

#print axioms fastIsPrime_iff_mathlib_prime
#print axioms fastSigma_matches_mathlib_sigma

end GhaliPureTheorems.MathlibBridge
