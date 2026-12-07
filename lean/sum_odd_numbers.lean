import Init

/-!
# Sum of the First `n` Odd Numbers

This file gives a self-contained, kernel-checked proof that the sum of the
first `n` odd natural numbers is exactly `n` squared:

  `sum over i in range n of (2 * i + 1) = n ^ 2`.

The development uses only Lean 4's core library, so it can be checked with a
plain `lean lean/sum_odd_numbers.lean` invocation (no Mathlib).  The finite sum
is represented with `List.range`, `List.map`, and `List.sum`, and the closed
form is proved by induction on `n`.  The inductive step reduces to the
arithmetic identity `n^2 + (2*n + 1) = (n + 1)^2`.

The Redblue companion files are `theorems/sum_odd_numbers.rb`,
`modules/SumOddNumbers.rb`, and `tests/sum_odd_numbers_test.rb`.
-/

namespace SumOddNumbers

/-- The sum of the first `n` odd numbers, represented as a finite list sum. -/
def sumOdd (n : Nat) : Nat :=
  ((List.range n).map (fun i => 2 * i + 1)).sum

/-- Removing the final term of the sum exposes the recurrence used by the
inductive step. -/
theorem sumOdd_succ (n : Nat) :
    sumOdd (n + 1) = sumOdd n + (2 * n + 1) := by
  unfold sumOdd
  rw [List.range_succ, List.map_append]
  simp [List.sum_append]

/-- The closed form of the successor square, expanded for `Nat` arithmetic. -/
theorem square_succ (n : Nat) :
    (n + 1) ^ 2 = n * n + n + n + 1 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  simp only [Nat.mul_one, Nat.one_mul]
  ac_rfl

/-- The sum of the first `n` odd numbers equals `n` squared. -/
theorem sum_odd_numbers (n : Nat) : sumOdd n = n ^ 2 := by
  induction n with
  | zero => simp [sumOdd]
  | succ n ih =>
      rw [sumOdd_succ, ih]
      rw [show n ^ 2 = n * n from Nat.pow_two n]
      rw [Nat.two_mul, square_succ]
      ac_rfl

/-- The same identity stated directly with `List.range` rather than the
auxiliary `sumOdd` definition. -/
theorem sum_odd_numbers_list (n : Nat) :
    ((List.range n).map (fun i => 2 * i + 1)).sum = n ^ 2 := by
  simpa [sumOdd] using sum_odd_numbers n

/-- The identity in explicit universal form. -/
theorem sum_odd_numbers_forall :
    ∀ n : Nat, ((List.range n).map (fun i => 2 * i + 1)).sum = n ^ 2 :=
  sum_odd_numbers_list

/-! ## Executable edge-case checks

These concrete instances exercise the identity at the boundary and at several
small values, and confirm that the sum is not silently equal to an adjacent
value. -/

example : sumOdd 0 = 0 := by decide
example : sumOdd 1 = 1 := by decide
example : sumOdd 2 = 4 := by decide
example : sumOdd 3 = 9 := by decide
example : sumOdd 5 = 25 := by decide
example : sumOdd 6 = 36 := by decide
example : sumOdd 10 = 100 := by decide
example : sumOdd 5 ≠ 24 := by decide
example : sumOdd 10 ≠ 99 := by decide
example : ((List.range 4).map (fun i => 2 * i + 1)).sum = 16 := by decide

#print axioms sum_odd_numbers

end SumOddNumbers
