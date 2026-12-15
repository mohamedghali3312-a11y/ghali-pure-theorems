/-!
# Preuve Déductive Pure : Réduction Projective des Tours Primorielles (V_n | V_{n+1})
Démontre sans aucun calcul externe (100 % déductif) que pour tous entiers V₁, V₂ > 0 :
1. Si V₁ divise V₂ et gcd(V₂, x) = 1, alors gcd(V₁, x) = 1.
2. Par réduction modulaire, gcd(V₁, x mod V₁) = 1 (cohérence de la projection Z/V₂Z ↠ Z/V₁Z).
3. Application directe aux tours primorielles V_{n+1} = V_n * p_{n+1}.
-/

namespace PureProjectiveWheel

/-- Lemme 1 : Monotonie de la coprimalité par divisibilité (si V₁ | V₂ et Coprime V₂ x, alors Coprime V₁ x). -/
theorem coprime_of_dvd_left {V₁ V₂ x : Nat} (hdvd : V₁ ∣ V₂) (hcop : Nat.Coprime V₂ x) :
    Nat.Coprime V₁ x := by
  unfold Nat.Coprime at *
  apply Nat.dvd_antisymm
  · rw [← hcop]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left V₁ x) hdvd) (Nat.gcd_dvd_right V₁ x)
  · exact Nat.one_dvd _

/-- Lemme 2 : Conservation de la coprimalité par réduction modulo V₁ (gcd(V₁, x) = gcd(V₁, x % V₁)). -/
theorem coprime_mod_iff (V₁ x : Nat) :
    Nat.Coprime V₁ x ↔ Nat.Coprime V₁ (x % V₁) := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec V₁ x, Nat.gcd_comm (x % V₁) V₁]

/--
Théorème Principal de Cohérence Projective :
Si une roue V₂ raffine une roue V₁ (V₁ | V₂), alors tout résidu x copremier avec V₂
se projette sur un résidu (x mod V₁) copremier avec V₁.
-/
theorem projective_wheel_coherence {V₁ V₂ x : Nat} (hdvd : V₁ ∣ V₂) (hcop : Nat.Coprime V₂ x) :
    Nat.Coprime V₁ (x % V₁) := by
  have h1 : Nat.Coprime V₁ x := coprime_of_dvd_left hdvd hcop
  exact (coprime_mod_iff V₁ x).mp h1

/-- Corollaire immédiat pour une extension primorielle V_{n+1} = V_n * p : -/
theorem primorial_step_projection (V_n p x : Nat) (hcop : Nat.Coprime (V_n * p) x) :
    Nat.Coprime V_n (x % V_n) :=
  projective_wheel_coherence (Nat.dvd_mul_right V_n p) hcop

-- Audit des axiomes : uniquement les axiomes standards du noyau Lean 4
#print axioms primorial_step_projection

end PureProjectiveWheel
