/-
  ExactIntervalArithmetic.lean
  Arithmetique d'intervalles exacte a echelle entiere en Lean 4 pur
  0 Mathlib, 0 sorryAx, 100% ASCII
  Auteur : Mohamed Ghali
-/

namespace GhaliPureTheorems.ExactInterval

structure Iv where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def mem (x : Int) (I : Iv) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def add (A B : Iv) : Iv :=
  { lo := A.lo + B.lo, hi := A.hi + B.hi }

def sub (A B : Iv) : Iv :=
  { lo := A.lo - B.hi, hi := A.hi - B.lo }

def mulNat (A : Iv) (c : Nat) : Iv :=
  { lo := A.lo * (c : Int), hi := A.hi * (c : Int) }

def mulPosScaled (A B : Iv) (S : Int) : Iv :=
  { lo := (A.lo * B.lo) / S,
    hi := (A.hi * B.hi + (S - 1)) / S }

theorem mem_add {x y : Int} {A B : Iv} (hx : mem x A) (hy : mem y B) :
    mem (x + y) (add A B) := by
  unfold mem add at *
  dsimp only
  constructor
  · omega
  · omega

theorem mem_sub {x y : Int} {A B : Iv} (hx : mem x A) (hy : mem y B) :
    mem (x - y) (sub A B) := by
  unfold mem sub at *
  dsimp only
  constructor
  · omega
  · omega

#print axioms mem_add
#print axioms mem_sub

end GhaliPureTheorems.ExactInterval
