import Init
import Lean.Elab.Command

/-!
# Sum of the First `n` Squares

This file gives a self-contained, kernel-checked proof of the classical formula
for the sum of the first `n` perfect squares:

  `sum over i in range n of (i + 1)^2 = n * (n + 1) * (2 * n + 1) / 6`.

Because natural-number division truncates, the development proves the
subtraction- and division-free identity first:

  `6 * sumSq n = n * (n + 1) * (2 * n + 1)`,

and then recovers the divided form using `Nat.div_eq_of_eq_mul_right` together
with the fact that `6` is positive.

The finite sum is represented with `List.range`, `List.map`, and `List.sum`.
The proof is by induction on `n`.  The base case `n = 0` is the empty sum.  In
the successor step we peel off the final square with `sumSq_succ`, distribute
the factor `6` with `Nat.mul_add`, apply the inductive hypothesis, and close the
cubic polynomial identity `succ_polynomial_identity`.

In Mathlib the successor step is a one-line algebraic normalization:

  `by ring_nf`

Here the same normalization is performed by Lean 4's kernel-checked `grind`
normalizer, so the file needs only `Init` and can be checked directly with
`lean lean/sum_of_squares_formula.lean` (no Mathlib import required).

The Redblue companion files are `theorems/sum_of_squares_formula.rb`,
`modules/SumOfSquaresFormula.rb`, and
`tests/sum_of_squares_formula_test.rb`.
-/

namespace SumOfSquaresFormula

/-- The sum of the first `n` squares, represented as a finite list sum over
`i = 0, ..., n - 1` of `(i + 1)^2` (equivalently, over `i = 1, ..., n` of
`i^2`). -/
def sumSq (n : Nat) : Nat :=
  ((List.range n).map (fun i => (i + 1) ^ 2)).sum

/-- Removing the final term of the sum exposes the recurrence used by the
inductive step. -/
theorem sumSq_succ (n : Nat) :
    sumSq (n + 1) = sumSq n + (n + 1) ^ 2 := by
  unfold sumSq
  rw [List.range_succ, List.map_append]
  simp [List.sum_append]

/-- The cubic polynomial identity underlying the successor step.  This is the
exact normalization that Mathlib's `ring_nf` performs; in this Mathlib-free
development it is discharged by Lean 4's kernel-checked `grind` normalizer. -/
theorem succ_polynomial_identity (n : Nat) :
    n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2
      = (n + 1) * ((n + 1) + 1) * (2 * (n + 1) + 1) := by
  grind

/-- The subtraction-free form of the formula: multiplying the finite sum by
`6` gives the cubic polynomial `n * (n + 1) * (2 * n + 1)`. -/
theorem six_mul_sumSq (n : Nat) :
    6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [sumSq]
  | succ n ih =>
      rw [sumSq_succ, Nat.mul_add, ih]
      exact succ_polynomial_identity n

/-- The divided form of the formula, valid because `6` is positive. -/
theorem sumSq_eq_div (n : Nat) :
    sumSq n = n * (n + 1) * (2 * n + 1) / 6 := by
  have h : n * (n + 1) * (2 * n + 1) = 6 * sumSq n := (six_mul_sumSq n).symm
  have hdiv : n * (n + 1) * (2 * n + 1) / 6 = sumSq n :=
    Nat.div_eq_of_eq_mul_right (by decide : 0 < 6) h
  exact hdiv.symm

/-- The canonical multiplication form of the sum-of-squares formula. -/
theorem sum_of_squares_formula (n : Nat) :
    6 * sumSq n = n * (n + 1) * (2 * n + 1) :=
  six_mul_sumSq n

/-- The canonical divided form of the sum-of-squares formula. -/
theorem sum_of_squares_formula_div (n : Nat) :
    sumSq n = n * (n + 1) * (2 * n + 1) / 6 :=
  sumSq_eq_div n

/-- The same identity stated directly with `List.range` rather than the
auxiliary `sumSq` definition. -/
theorem sum_of_squares_formula_list (n : Nat) :
    ((List.range n).map (fun i => (i + 1) ^ 2)).sum
      = n * (n + 1) * (2 * n + 1) / 6 := by
  simpa [sumSq] using sumSq_eq_div n

/-- The identity in explicit universal form. -/
theorem sum_of_squares_formula_forall :
    ∀ n : Nat,
      ((List.range n).map (fun i => (i + 1) ^ 2)).sum
        = n * (n + 1) * (2 * n + 1) / 6 :=
  sum_of_squares_formula_list

/-! ## Executable edge-case checks

These concrete instances exercise the identity at the boundary and at several
small values, and confirm that the sum is not silently equal to an adjacent
value. -/

example : sumSq 0 = 0 := by decide
example : sumSq 1 = 1 := by decide
example : sumSq 2 = 5 := by decide
example : sumSq 3 = 14 := by decide
example : sumSq 4 = 30 := by decide
example : sumSq 5 = 55 := by decide
example : sumSq 6 = 91 := by decide
example : sumSq 10 = 385 := by decide
example : sumSq 5 ≠ 54 := by decide
example : sumSq 10 ≠ 384 := by decide
example : 6 * sumSq 5 = 330 := by decide
example : ((List.range 4).map (fun i => (i + 1) ^ 2)).sum = 30 := by decide

#print axioms sumSq_succ
#print axioms succ_polynomial_identity
#print axioms six_mul_sumSq
#print axioms sumSq_eq_div
#print axioms sum_of_squares_formula
#print axioms sum_of_squares_formula_div
#print axioms sum_of_squares_formula_list
#print axioms sum_of_squares_formula_forall

/- Fail compilation if any exported sum-of-squares theorem depends on axioms
beyond the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).  This rejects locally declared nonstandard axioms as well as
unproven placeholder axioms. -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``SumOfSquaresFormula.sumSq_succ,
     ``SumOfSquaresFormula.succ_polynomial_identity,
     ``SumOfSquaresFormula.six_mul_sumSq,
     ``SumOfSquaresFormula.sumSq_eq_div,
     ``SumOfSquaresFormula.sum_of_squares_formula,
     ``SumOfSquaresFormula.sum_of_squares_formula_div,
     ``SumOfSquaresFormula.sum_of_squares_formula_list,
     ``SumOfSquaresFormula.sum_of_squares_formula_forall]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"

end SumOfSquaresFormula
