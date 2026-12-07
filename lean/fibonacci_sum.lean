import Init
import Init.Omega

/-!
# Sum of the First `n` Fibonacci Numbers

This file gives a self-contained, kernel-checked proof that the sum of the first
`n` Fibonacci numbers is exactly `fib (n + 1) - 1`:

  `sum over i in range n of fib i = fib (n + 1) - 1`.

The Fibonacci sequence is defined by the standard recursion

  `fib 0 = 0`, `fib 1 = 1`, and `fib (n + 2) = fib (n + 1) + fib n`.

The finite sum is represented with `List.range`, `List.map`, and `List.sum`.
The closed form is proved by induction on `n`.  The base case `n = 0` gives
`0 = fib 1 - 1`.  In the successor case we peel off the final term with
`fibSum_succ`, apply the inductive hypothesis, and use the recurrence
`fib (n + 2) = fib (n + 1) + fib n`.  Since natural-number subtraction
truncates at zero, the final step uses the auxiliary bound
`1 ≤ fib (n + 2)` (and its corollary `1 ≤ fib (n + 1)`) together with `omega`.

The Redblue companion files are `theorems/fibonacci_sum.rb`,
`modules/FibonacciSum.rb`, and `tests/fibonacci_sum_test.rb`.
-/

namespace FibonacciSum

/-- The Fibonacci sequence defined by the standard recursion. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- The sum of the first `n` Fibonacci numbers, as a finite list sum. -/
def fibSum (n : Nat) : Nat :=
  ((List.range n).map fib).sum

/-- The defining recurrence for the Fibonacci sequence. -/
theorem fib_add_two (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

/-- Removing the final term of the sum exposes the recurrence used by the
inductive step. -/
theorem fibSum_succ (n : Nat) : fibSum (n + 1) = fibSum n + fib n := by
  unfold fibSum
  rw [List.range_succ, List.map_append]
  simp [List.sum_append]

/-- Every Fibonacci number from index `2` onward is at least one.  This is the
auxiliary bound that makes the truncated natural-number subtraction behave like
ordinary subtraction in the closed form. -/
theorem fib_add_two_ge_one (n : Nat) : 1 ≤ fib (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
      change 1 ≤ fib ((n + 1) + 2)
      rw [fib_add_two]
      rw [show (n + 1) + 1 = n + 2 from rfl]
      omega

/-- Every Fibonacci number from index `1` onward is at least one. -/
theorem fib_pos (n : Nat) : 1 ≤ fib (n + 1) := by
  cases n with
  | zero => decide
  | succ n => exact fib_add_two_ge_one n

/-- The subtraction-free form of the closed identity: adding one to the finite
sum gives the next Fibonacci number. -/
theorem fibSum_add_one (n : Nat) : fibSum n + 1 = fib (n + 1) := by
  induction n with
  | zero => simp [fibSum, fib]
  | succ n ih =>
      calc fibSum (n + 1) + 1 = (fibSum n + fib n) + 1 := by rw [fibSum_succ]
        _ = (fibSum n + 1) + fib n := by ac_rfl
        _ = fib (n + 1) + fib n := by rw [ih]
        _ = fib (n + 2) := by rw [fib_add_two]

/-- The sum of the first `n` Fibonacci numbers equals `fib (n + 1) - 1`. -/
theorem fibonacci_sum (n : Nat) : fibSum n = fib (n + 1) - 1 := by
  have h := fibSum_add_one n
  have hp : 1 ≤ fib (n + 1) := fib_pos n
  omega

/-- The same identity stated directly with `List.range` rather than the
auxiliary `fibSum` definition. -/
theorem fibonacci_sum_list (n : Nat) :
    ((List.range n).map fib).sum = fib (n + 1) - 1 := by
  simpa [fibSum] using fibonacci_sum n

/-- The identity in explicit universal form. -/
theorem fibonacci_sum_forall :
    ∀ n : Nat, ((List.range n).map fib).sum = fib (n + 1) - 1 :=
  fibonacci_sum_list

/-! ## Executable edge-case checks

These concrete instances exercise the identity at the boundary and at several
small values, and confirm that the sum is not silently equal to an adjacent
value. -/

example : fibSum 0 = 0 := by decide
example : fibSum 1 = 0 := by decide
example : fibSum 2 = 1 := by decide
example : fibSum 3 = 2 := by decide
example : fibSum 4 = 4 := by decide
example : fibSum 5 = 7 := by decide
example : fibSum 6 = 12 := by decide
example : fibSum 10 = 88 := by decide
example : fibSum 5 ≠ 6 := by decide
example : fibSum 10 ≠ 87 := by decide
example : ((List.range 6).map fib).sum = 12 := by decide

#print axioms fibonacci_sum

end FibonacciSum
