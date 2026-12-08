import Init
import Lean.Elab.Command

/-!
# Gauss Sum Formula for Triangular Numbers

This file gives a self-contained, kernel-checked proof of Gauss's triangular
number formula:

  `2 * sum over i in range n of (i + 1) = n * (n + 1)`,

equivalently

  `sum over i in range n of (i + 1) = n * (n + 1) / 2`.

The finite sum is represented with `List.range`, `List.map`, and `List.sum`, so
the statement uses the same bounded-sum shape as the other Rean developments.
The proof is by induction on `n`.  The successor case peels the final summand
`n + 1` off the range sum with `triSum_succ` (the `Nat.sum_range_succ`-style
rewrite), distributes the factor `2` with `Nat.mul_add`, applies the inductive
hypothesis, and closes the remaining arithmetic identity.

The Redblue companion files are `theorems/triangular_number.rb`,
`modules/TriangularNumber.rb`, and `tests/triangular_number_test.rb`.
-/

namespace TriangularNumber

/-- The sum `1 + 2 + ... + n`, represented as a finite list sum over
`i = 0, ..., n - 1` of `i + 1`. -/
def triSum (n : Nat) : Nat :=
  ((List.range n).map (fun i => i + 1)).sum

/-- Removing the final term of the sum exposes the successor recurrence. -/
theorem triSum_succ (n : Nat) :
    triSum (n + 1) = triSum n + (n + 1) := by
  unfold triSum
  rw [List.range_succ, List.map_append]
  simp [List.sum_append]

/-- The arithmetic identity underlying the successor step. -/
theorem triangular_succ_identity (n : Nat) :
    n * (n + 1) + 2 * (n + 1) = (n + 1) * ((n + 1) + 1) := by
  grind

/-- Gauss's formula in its division-free form. -/
theorem two_mul_triSum (n : Nat) :
    2 * triSum n = n * (n + 1) := by
  induction n with
  | zero => simp [triSum]
  | succ n ih =>
      rw [triSum_succ, Nat.mul_add, ih]
      exact triangular_succ_identity n

/-- Gauss's formula in its divided form. -/
theorem triSum_eq_div (n : Nat) :
    triSum n = n * (n + 1) / 2 := by
  have h : n * (n + 1) = 2 * triSum n := (two_mul_triSum n).symm
  have hdiv : n * (n + 1) / 2 = triSum n :=
    Nat.div_eq_of_eq_mul_right (by decide : 0 < 2) h
  exact hdiv.symm

/-- The canonical multiplication form of the triangular-number formula. -/
theorem triangular_number (n : Nat) :
    2 * triSum n = n * (n + 1) :=
  two_mul_triSum n

/-- The canonical divided form of the triangular-number formula. -/
theorem triangular_number_div (n : Nat) :
    triSum n = n * (n + 1) / 2 :=
  triSum_eq_div n

/-- The identity stated directly with `List.range` rather than the auxiliary
`triSum` definition. -/
theorem triangular_number_list (n : Nat) :
    2 * ((List.range n).map (fun i => i + 1)).sum = n * (n + 1) := by
  simpa [triSum] using two_mul_triSum n

/-- The identity in explicit universal form. -/
theorem triangular_number_forall :
    ∀ n : Nat,
      2 * ((List.range n).map (fun i => i + 1)).sum = n * (n + 1) :=
  triangular_number_list

/-! ## Executable edge-case checks -/

example : triSum 0 = 0 := by decide
example : triSum 1 = 1 := by decide
example : triSum 2 = 3 := by decide
example : triSum 3 = 6 := by decide
example : triSum 4 = 10 := by decide
example : triSum 5 = 15 := by decide
example : triSum 6 = 21 := by decide
example : triSum 10 = 55 := by decide
example : triSum 5 ≠ 14 := by decide
example : triSum 10 ≠ 54 := by decide
example : 2 * triSum 5 = 30 := by decide
example : 2 * triSum 10 = 110 := by decide
example : ((List.range 4).map (fun i => i + 1)).sum = 10 := by decide

#print axioms triSum_succ
#print axioms triangular_succ_identity
#print axioms two_mul_triSum
#print axioms triSum_eq_div
#print axioms triangular_number
#print axioms triangular_number_div
#print axioms triangular_number_list
#print axioms triangular_number_forall

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``TriangularNumber.triSum_succ,
     ``TriangularNumber.triangular_succ_identity,
     ``TriangularNumber.two_mul_triSum,
     ``TriangularNumber.triSum_eq_div,
     ``TriangularNumber.triangular_number,
     ``TriangularNumber.triangular_number_div,
     ``TriangularNumber.triangular_number_list,
     ``TriangularNumber.triangular_number_forall]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"

end TriangularNumber
