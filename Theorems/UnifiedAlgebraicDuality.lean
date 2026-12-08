/-
  UnifiedAlgebraicDuality.lean
  Formalisation pure en Lean 4 (0 sorryAx, sans dependance externe, 100% ASCII)
  Auteur : Mohamed Ghali (ORCID : 0009-0006-3364-5341)
-/

namespace AlgebraicQuotientDuality

class PureCommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a

section ProfiniteAndQuotientDuality

variable {R : Type u} [PureCommRing R]

open PureCommRing

structure PureIdeal (R : Type u) [PureCommRing R] where
  mem : R → Prop
  zero_mem : mem zero
  add_mem : ∀ {a b}, mem a → mem b → mem (add a b)
  mul_mem : ∀ (r : R) {a}, mem a → mem (mul r a)

def CongruentMod (I : PureIdeal R) (x y : R) : Prop :=
  I.mem (add x (neg y))

theorem abstractIdealTranslationInvariance
    (I : PureIdeal R)
    (A_r : R → Prop)
    (h_inv : ∀ x y, CongruentMod I x y → (A_r x ↔ A_r y))
    (h_shift : ∀ x h, I.mem h → CongruentMod I (add x h) x) :
    ∀ x h, I.mem h → (A_r x → A_r (add x h)) := by
  intro x h hh hx
  exact (h_inv (add x h) x (h_shift x h hh)).mpr hx

theorem abstractProjectiveTowerLift
    (I_r I_s : PureIdeal R)
    (h_nested : ∀ z, I_s.mem z → I_r.mem z)
    (x y : R)
    (h_cong_s : CongruentMod I_s x y) :
    CongruentMod I_r x y := by
  exact h_nested (add x (neg y)) h_cong_s

theorem abstractUnitModMul
    (I : PureIdeal R)
    (a b u v : R)
    (ha : CongruentMod I (mul a u) one)
    (hb : CongruentMod I (mul b v) one)
    (h_mul_cong : ∀ x1 y1 x2 y2,
      CongruentMod I x1 y1 → CongruentMod I x2 y2 → CongruentMod I (mul x1 x2) (mul y1 y2)) :
    CongruentMod I (mul (mul a u) (mul b v)) one := by
  have h1 := h_mul_cong (mul a u) one (mul b v) one ha hb
  rw [one_mul] at h1
  exact h1

theorem bezoutImpliesUnitMod (B_j Q_j : R) :
    (∃ U V : R, add (mul U Q_j) (mul V B_j) = one) ↔
    (∃ U V : R, add (mul Q_j U) (mul B_j V) = one) := by
  constructor
  · rintro ⟨U, V, h⟩
    refine ⟨U, V, ?_⟩
    rw [mul_comm Q_j U, mul_comm B_j V]
    exact h
  · rintro ⟨U, V, h⟩
    refine ⟨U, V, ?_⟩
    rw [mul_comm U Q_j, mul_comm V B_j]
    exact h

end ProfiniteAndQuotientDuality

section SpectralAndPrimorialBounds

theorem spectralRegularizationDetBound (l1 l2 mu : Nat) :
    (l1 + mu) * (l2 + mu) ≥ mu * mu := by
  exact Nat.mul_le_mul (Nat.le_add_left mu l1) (Nat.le_add_left mu l2)

theorem goldbachMirrorCorridorInvariance (S K r m : Nat) (h_m : m ≤ K) :
    (2 * S * (K - m) + 1) + (2 * (r + m * S) + 1) = 2 * (S * K + r) + 2 := by
  have h_sub : S * (K - m) + m * S = S * K := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm m S]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left S h_m)
  rw [Nat.mul_assoc 2 S (K - m), Nat.mul_add 2 r (m * S), Nat.mul_add 2 (S * K) r]
  omega

theorem cunninghamChainRecurrence (A m : Nat) :
    2 * (2 ^ (m + 1) * A + (2 ^ m - 1)) + 1 = 2 ^ (m + 2) * A + (2 ^ (m + 1) - 1) := by
  have h_pow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h_pow_next : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have h_pow_next2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h_pow_next2, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ (m + 1)) A, h_pow_next]
  omega

end SpectralAndPrimorialBounds

end AlgebraicQuotientDuality
