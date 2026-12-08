import Init.Data.Nat.Div.Basic
import Init.Omega

/-!
# Euclidean Division Algorithm

For every pair of natural numbers `a` and `b` with `0 < b`, there are natural
numbers `q` (the quotient) and `r` (the remainder) such that

`a = b * q + r` and `r < b`.

The proof takes the canonical witnesses `q = a / b` and `r = a % b`.
Existence is exactly `Nat.div_add_mod` together with `Nat.mod_lt`.  Uniqueness
is derived from the division bounds: if `a = b * q + r` with `r < b`, then
`q * b ≤ a < (q + 1) * b`, so `Nat.div_eq_of_lt_le` identifies `q` with
`a / b`; cancelling the common left summand then identifies `r` with `a % b`.

This is the Lean 4 companion of `modules/EuclideanDivision.rb`,
`theorems/euclidean_division.rb`, and `tests/euclidean_division_test.rb`.
-/

namespace EuclideanDivision

/-- Existence of the quotient and remainder for a positive divisor. -/
theorem euclidean_division_exists (a b : Nat) (hb : 0 < b) :
    ∃ q r : Nat, a = b * q + r ∧ r < b := by
  refine ⟨a / b, a % b, ?_, ?_⟩
  · exact (Nat.div_add_mod a b).symm
  · exact Nat.mod_lt a hb

/-- Uniqueness of the quotient and remainder for a positive divisor.

If two decompositions `a = b * q₁ + r₁` and `a = b * q₂ + r₂` both have
remainders below `b`, then both quotients equal `a / b` and both remainders
equal `a % b`. -/
theorem euclidean_division_unique (a b q₁ r₁ q₂ r₂ : Nat) (_hb : 0 < b)
    (h₁ : a = b * q₁ + r₁) (hr₁ : r₁ < b)
    (h₂ : a = b * q₂ + r₂) (hr₂ : r₂ < b) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hq₁ : q₁ = a / b := by
    exact (Nat.div_eq_of_lt_le
      (k := q₁) (n := b) (m := a)
      (by calc
        q₁ * b = b * q₁ := Nat.mul_comm q₁ b
        _ ≤ b * q₁ + r₁ := Nat.le_add_right _ _
        _ = a := h₁.symm)
      (by calc
        a = b * q₁ + r₁ := h₁
        _ < b * q₁ + b := Nat.add_lt_add_left hr₁ _
        _ = b * (q₁ + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (q₁ + 1) * b := Nat.mul_comm _ _)).symm
  have hq₂ : q₂ = a / b := by
    exact (Nat.div_eq_of_lt_le
      (k := q₂) (n := b) (m := a)
      (by calc
        q₂ * b = b * q₂ := Nat.mul_comm q₂ b
        _ ≤ b * q₂ + r₂ := Nat.le_add_right _ _
        _ = a := h₂.symm)
      (by calc
        a = b * q₂ + r₂ := h₂
        _ < b * q₂ + b := Nat.add_lt_add_left hr₂ _
        _ = b * (q₂ + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (q₂ + 1) * b := Nat.mul_comm _ _)).symm
  have hr₁' : r₁ = a % b := by
    have h₁' : b * (a / b) + r₁ = a := by
      calc
        b * (a / b) + r₁ = b * q₁ + r₁ := by rw [hq₁]
        _ = a := h₁.symm
    have hsum : b * (a / b) + r₁ = b * (a / b) + a % b := by
      rw [h₁', Nat.div_add_mod a b]
    exact Nat.add_left_cancel hsum
  have hr₂' : r₂ = a % b := by
    have h₂' : b * (a / b) + r₂ = a := by
      calc
        b * (a / b) + r₂ = b * q₂ + r₂ := by rw [hq₂]
        _ = a := h₂.symm
    have hsum : b * (a / b) + r₂ = b * (a / b) + a % b := by
      rw [h₂', Nat.div_add_mod a b]
    exact Nat.add_left_cancel hsum
  exact ⟨hq₁.trans hq₂.symm, hr₁'.trans hr₂'.symm⟩

/-- Existence together with uniqueness, stated without requiring the
`ExistsUnique` notation (which is not part of the Lean core prelude). -/
theorem euclidean_division_exists_unique (a b : Nat) (hb : 0 < b) :
    ∃ q r : Nat, a = b * q + r ∧ r < b ∧
      (∀ q' r' : Nat, a = b * q' + r' → r' < b → q' = q ∧ r' = r) := by
  refine ⟨a / b, a % b, (Nat.div_add_mod a b).symm, Nat.mod_lt a hb, ?_⟩
  intro q' r' h' hr'
  exact euclidean_division_unique a b q' r' (a / b) (a % b) hb h' hr'
    (Nat.div_add_mod a b).symm (Nat.mod_lt a hb)

/-- The Euclidean division algorithm: every natural number is a multiple of a
positive divisor plus a strictly smaller remainder. -/
theorem euclidean_division (a b : Nat) (hb : 0 < b) :
    ∃ q r : Nat, a = b * q + r ∧ r < b :=
  euclidean_division_exists a b hb

example : 17 / 5 = 3 := rfl
example : 17 % 5 = 2 := rfl
example : 17 = 5 * 3 + 2 := rfl
example : (0 : Nat) % 5 = 0 := rfl

#check euclidean_division_exists
#check euclidean_division_unique
#check euclidean_division_exists_unique
#check euclidean_division
#print axioms euclidean_division
#print axioms euclidean_division_exists_unique

end EuclideanDivision
