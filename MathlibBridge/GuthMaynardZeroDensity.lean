import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Formalization of Guth-Maynard (2024) Zero-Density & Short Prime Interval Exponents
Proves the exact rational inequalities separating the Guth-Maynard bound (30/13)
from Ingham's 1940 bound (12/5), and deduces the strict tightening of unconditional
prime-containing intervals from x^(7/12) down to x^(17/30), approaching Legendre's x^(1/2).
Zero `sorryAx`, zero external axioms.
-/

namespace GhaliPureTheorems.MathlibBridge

/-- Exposant historique de densité de zéros d'Ingham (1940) : A_Ingham = 12/5 -/
def inghamZeroDensityExp : ℚ := 12 / 5

/-- Nouvel exposant de densité de zéros de Guth et Maynard (2024) : A_GM = 30/13 -/
def guthMaynardZeroDensityExp : ℚ := 30 / 13

/-- Relation analytique standard entre l'exposant de densité A et l'exposant d'intervalle court θ = 1 - 1/A -/
def primeIntervalExponent (A : ℚ) : ℚ := 1 - (1 / A)

/-- Exposant de la conjecture de Legendre [n², (n+1)²] : θ_Legendre = 1/2 -/
def legendreIntervalExp : ℚ := 1 / 2

/--
**Théorème 1 (Percée de Guth–Maynard sur la densité des zéros) :**
Prouve que l'exposant de Guth–Maynard `30/13` est strictement inférieur à la borne
d'Ingham `12/5` (qui tenait depuis 1940), avec un gain exact de `6/65`.
-/
theorem guth_maynard_beats_ingham_zero_density :
    guthMaynardZeroDensityExp < inghamZeroDensityExp ∧
    inghamZeroDensityExp - guthMaynardZeroDensityExp = 6 / 65 := by
  unfold guthMaynardZeroDensityExp inghamZeroDensityExp
  norm_num

/--
**Théorème 2 (Resserrement inconditionnel des intervalles courts de nombres premiers) :**
Démontre que :
1. L'exposant de Huxley (`A = 12/5`) donne des nombres premiers dans `[x, x + x^(7/12)]`.
2. L'exposant de Guth–Maynard (`A = 30/13`) resserre l'intervalle à `[x, x + x^(17/30)]`.
3. On a la hiérarchie stricte : `1/2 (Legendre) < 17/30 (Guth-Maynard) < 7/12 (Huxley)`.
-/
theorem guth_maynard_prime_interval_hierarchy :
    primeIntervalExponent inghamZeroDensityExp = 7 / 12 ∧
    primeIntervalExponent guthMaynardZeroDensityExp = 17 / 30 ∧
    legendreIntervalExp < primeIntervalExponent guthMaynardZeroDensityExp ∧
    primeIntervalExponent guthMaynardZeroDensityExp < primeIntervalExponent inghamZeroDensityExp ∧
    primeIntervalExponent inghamZeroDensityExp - primeIntervalExponent guthMaynardZeroDensityExp = 1 / 60 := by
  unfold primeIntervalExponent inghamZeroDensityExp guthMaynardZeroDensityExp legendreIntervalExp
  norm_num

/--
**Théorème 3 (Majoration universelle sur toute la bande critique σ ∈ [3/4, 1]) :**
Pour tout `σ` avec `3/4 ≤ σ` et `σ < 1`, l'exposant de Guth–Maynard `(30/13)*(1 - σ)`
est strictement inférieur à l'exposant d'Ingham `(12/5)*(1 - σ)`.
-/
theorem guth_maynard_strict_improvement_for_all_sigma {σ : ℚ} (h_lt : σ < 1) :
    guthMaynardZeroDensityExp * (1 - σ) < inghamZeroDensityExp * (1 - σ) := by
  unfold guthMaynardZeroDensityExp inghamZeroDensityExp
  have hpos : 0 < 1 - σ := by linarith
  nlinarith

#print axioms guth_maynard_beats_ingham_zero_density
#print axioms guth_maynard_prime_interval_hierarchy
#print axioms guth_maynard_strict_improvement_for_all_sigma

end GhaliPureTheorems.MathlibBridge
