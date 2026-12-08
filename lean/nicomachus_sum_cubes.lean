import Init
import Init.Grind
import Lean.Elab.Command

/-!
# Nicomachus's Theorem: The Sum of the First `n` Cubes

This file gives a self-contained, kernel-checked proof of Nicomachus's theorem:
the sum of the cubes of the first `n` natural numbers equals the square of the
sum of those same numbers,

  `sum over i in range n of i^3 = (sum over i in range n of i)^2`.

The finite sums are represented with `List.range`, `List.map`, and `List.sum`, so
the development uses only Lean 4's core library and can be checked with a plain
`lean lean/nicomachus_sum_cubes.lean` invocation (no Mathlib).

The proof is by induction on `n`.  The key auxiliary fact is the triangular
number relation `2 * triSum n = n * (n - 1)`, which is the subtraction-free form
of the classical closed form `n * (n + 1) / 2` for the shifted range
`0, 1, ..., n`.  In the inductive step the two recurrences peel off the final
term, the inductive hypothesis squares the previous triangular sum, and the
remaining polynomial identity is discharged by the `grind` arithmetic tactic.

The Redblue companion files are `theorems/nicomachus_sum_cubes.rb`,
`modules/NicomachusSumCubes.rb`, and `tests/nicomachus_sum_cubes_test.rb`.
-/

namespace NicomachusSumCubes

/-- The sum of the first `n` natural numbers, as a finite list sum. -/
def triSum (n : Nat) : Nat :=
  (List.range n).sum

/-- The sum of the cubes of the first `n` natural numbers, as a finite list sum. -/
def cubeSum (n : Nat) : Nat :=
  ((List.range n).map (fun i => i ^ 3)).sum

/-- Removing the final term exposes the recurrence used by the inductive step. -/
theorem triSum_succ (n : Nat) : triSum (n + 1) = triSum n + n := by
  unfold triSum
  rw [List.range_succ]
  simp [List.sum_append]

/-- Removing the final cube exposes the recurrence used by the inductive step. -/
theorem cubeSum_succ (n : Nat) : cubeSum (n + 1) = cubeSum n + n ^ 3 := by
  unfold cubeSum
  rw [List.range_succ, List.map_append]
  simp [List.sum_append]

/-- The triangular-number closed form for the shifted range `0, 1, ..., n`,
written without division as `2 * triSum (n + 1) = (n + 1) * n`. -/
theorem double_triSum_succ (n : Nat) : 2 * triSum (n + 1) = (n + 1) * n := by
  induction n with
  | zero => simp [triSum]
  | succ n ih =>
      rw [triSum_succ, Nat.mul_add, ih]
      grind

/-- The triangular-number closed form for the range `0, 1, ..., n - 1`,
written without division as `2 * triSum n = n * (n - 1)`. -/
theorem double_triSum (n : Nat) : 2 * triSum n = n * (n - 1) := by
  cases n with
  | zero => simp [triSum]
  | succ n =>
      rw [Nat.succ_sub_one]
      exact double_triSum_succ n

/-- The algebraic core of the inductive step.  Given the triangular-number
relation `2 * a = n * (n - 1)`, the next cube compensates exactly for the
increase in the square of the triangular sum. -/
theorem nicomachus_step (a n : Nat) (h : 2 * a = n * (n - 1)) :
    a ^ 2 + n ^ 3 = (a + n) ^ 2 := by
  cases n with
  | zero => simp at h; grind
  | succ n =>
      rw [Nat.succ_sub_one] at h
      grind

/-- Nicomachus's theorem: the sum of the first `n` cubes equals the square of
the sum of the first `n` natural numbers. -/
theorem nicomachus_sum_cubes (n : Nat) : cubeSum n = triSum n ^ 2 := by
  induction n with
  | zero => simp [cubeSum, triSum]
  | succ n ih =>
      rw [cubeSum_succ, triSum_succ, ih]
      exact nicomachus_step (triSum n) n (double_triSum n)

/-- The same identity stated directly with `List.range` rather than the
auxiliary definitions. -/
theorem nicomachus_sum_cubes_list (n : Nat) :
    ((List.range n).map (fun i => i ^ 3)).sum = ((List.range n).sum) ^ 2 := by
  simpa [cubeSum, triSum] using nicomachus_sum_cubes n

/-- The identity in explicit universal form. -/
theorem nicomachus_sum_cubes_forall :
    ∀ n : Nat,
      ((List.range n).map (fun i => i ^ 3)).sum = ((List.range n).sum) ^ 2 :=
  nicomachus_sum_cubes_list

/-- The classical form over the shifted range `0, 1, ..., n`, whose triangular
sum has the usual closed form `n * (n + 1) / 2`. -/
theorem nicomachus_sum_cubes_shifted (n : Nat) :
    ((List.range (n + 1)).map (fun i => i ^ 3)).sum =
      ((List.range (n + 1)).sum) ^ 2 := by
  simpa using nicomachus_sum_cubes_list (n + 1)

/-! ## Executable edge-case checks

These concrete instances exercise the identity at the boundary and at several
small values, and confirm that the sum is not silently equal to an adjacent
value. -/

example : cubeSum 0 = 0 := by decide
example : cubeSum 1 = 0 := by decide
example : cubeSum 2 = 1 := by decide
example : cubeSum 3 = 9 := by decide
example : cubeSum 4 = 36 := by decide
example : cubeSum 5 = 100 := by decide
example : cubeSum 6 = 225 := by decide
example : cubeSum 10 = 2025 := by decide
example : cubeSum 5 ≠ 99 := by decide
example : cubeSum 10 ≠ 2024 := by decide
example : cubeSum 7 = 441 := by decide
example : cubeSum 0 ≠ 1 := by decide
example : triSum 0 = 0 := by decide
example : triSum 6 = 15 := by decide
example : triSum 10 = 45 := by decide
example : ((List.range 6).map (fun i => i ^ 3)).sum = 225 := by decide
example : ((List.range 7).map (fun i => i ^ 3)).sum = ((List.range 7).sum) ^ 2 := by decide

#check @nicomachus_sum_cubes
#check @nicomachus_sum_cubes_shifted
#check @double_triSum_succ
#print axioms nicomachus_sum_cubes

/- Fail compilation if any exported Nicomachus theorem depends on axioms beyond
the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
This rejects locally declared nonstandard axioms as well as unproven
placeholders. -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``NicomachusSumCubes.nicomachus_sum_cubes,
     ``NicomachusSumCubes.nicomachus_sum_cubes_list,
     ``NicomachusSumCubes.nicomachus_sum_cubes_forall,
     ``NicomachusSumCubes.nicomachus_sum_cubes_shifted]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"

end NicomachusSumCubes
