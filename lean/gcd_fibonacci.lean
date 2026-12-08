import Init
import Init.Omega
import Lean.Elab.Command

/-!
# GCD of Fibonacci Numbers

This file gives a self-contained, kernel-checked proof that the greatest common
divisor of two Fibonacci numbers is the Fibonacci number indexed by the
greatest common divisor of their indices:

  `Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n)`.

The Fibonacci sequence is defined by the standard recursion

  `fib 0 = 0`, `fib 1 = 1`, and `fib (n + 2) = fib (n + 1) + fib n`.

The proof follows the classical Euclidean strategy.

1. `fib_add_succ` and `fib_add` establish the Fibonacci addition formula
   `fib (a + b) = fib (a + 1) * fib b + fib a * fib (b - 1)` for `0 < b`.
2. `fib_coprime_succ` shows that consecutive Fibonacci numbers are coprime.
3. `fib_gcd_step_aux` (and its symmetric form `fib_gcd_add`) combines the
   addition formula with the coprime condition to prove

     `Nat.gcd (fib (n + m)) (fib m) = Nat.gcd (fib n) (fib m)`.

4. `fib_gcd_mul_add` iterates that shift across a multiple of `m`, and
   `fib_gcd_mod` reduces `fib n` modulo `fib m` to `fib (n % m)`.
5. `gcd_fibonacci` runs `Nat.gcd.induction` (strong recursion on the Euclidean
   algorithm), closes the zero case with `Nat.gcd_zero_left`, and rewrites the
   successor case with `Nat.gcd_rec` and `fib_gcd_mod`.

The development uses only Lean 4's core library, so it is checked by a plain
`lean lean/gcd_fibonacci.lean` invocation without Mathlib.  The Redblue
companion files are `theorems/gcd_fibonacci.rb`, `modules/GcdFibonacci.rb`, and
`tests/gcd_fibonacci_test.rb`.
-/

namespace GcdFibonacci

/-- The Fibonacci sequence defined by the standard recurrence. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- The defining recurrence for the Fibonacci sequence. -/
theorem fib_add_two (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

/-- The addition formula in successor form:
`fib (a + b + 1) = fib (a + 1) * fib (b + 1) + fib a * fib b`. -/
theorem fib_add_succ (a b : Nat) :
    fib (a + b + 1) = fib (a + 1) * fib (b + 1) + fib a * fib b := by
  induction a generalizing b with
  | zero => simp [fib]
  | succ a ih =>
      cases b with
      | zero =>
          simp [fib]
      | succ b =>
          rw [show (a + 1) + (b + 1) + 1 = (a + b + 1) + 2 by omega]
          rw [fib_add_two]
          rw [show a + b + 1 + 1 = a + (b + 1) + 1 by omega]
          rw [ih (b + 1)]
          rw [ih b]
          rw [show a + 1 + 1 = a + 2 by omega, fib_add_two a]
          rw [show b + 1 + 1 = b + 2 by omega, fib_add_two b]
          simp only [Nat.mul_add, Nat.add_mul]
          ac_rfl

/-- The Fibonacci addition formula:
`fib (a + b) = fib (a + 1) * fib b + fib a * fib (b - 1)` for `0 < b`. -/
theorem fib_add (a b : Nat) (hb : 0 < b) :
    fib (a + b) = fib (a + 1) * fib b + fib a * fib (b - 1) := by
  have h := fib_add_succ a (b - 1)
  rw [show a + (b - 1) + 1 = a + b by omega] at h
  rw [show (b - 1) + 1 = b by omega] at h
  exact h

/-- Consecutive Fibonacci numbers are coprime. -/
theorem fib_coprime_succ (n : Nat) : Nat.gcd (fib n) (fib (n + 1)) = 1 := by
  induction n with
  | zero => simp [fib]
  | succ n ih =>
      rw [show n + 1 + 1 = n + 2 by omega]
      rw [fib_add_two n]
      rw [Nat.gcd_self_add_right]
      rw [Nat.gcd_comm]
      exact ih

/-- The Euclidean shift identity used by the recursion:
`gcd (fib (n + m)) (fib m) = gcd (fib n) (fib m)` for `0 < m`. -/
theorem fib_gcd_add (m n : Nat) (hm : 0 < m) :
    Nat.gcd (fib (n + m)) (fib m) = Nat.gcd (fib n) (fib m) := by
  rw [Nat.gcd_comm (fib (n + m)) (fib m)]
  rw [Nat.gcd_comm (fib n) (fib m)]
  rw [fib_add n m hm]
  rw [Nat.mul_comm (fib (n + 1)) (fib m)]
  rw [Nat.gcd_mul_left_add_right]
  rw [Nat.mul_comm (fib n) (fib (m - 1))]
  have hcop : Nat.gcd (fib m) (fib (m - 1)) = 1 := by
    have h := fib_coprime_succ (m - 1)
    rw [show (m - 1) + 1 = m by omega] at h
    rw [Nat.gcd_comm] at h
    exact h
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one hcop]

/-- The same Euclidean shift written with the subtraction index first. -/
theorem fib_gcd_step_aux (m a : Nat) (hm : 0 < m) :
    Nat.gcd (fib m) (fib (a + m)) = Nat.gcd (fib m) (fib a) := by
  rw [Nat.gcd_comm (fib m) (fib (a + m))]
  rw [Nat.gcd_comm (fib m) (fib a)]
  exact fib_gcd_add m a hm

/-- Iterating the Euclidean shift across a multiple of `m`:
`gcd (fib m) (fib (k * m + r)) = gcd (fib m) (fib r)`. -/
theorem fib_gcd_mul_add (m r k : Nat) (hm : 0 < m) :
    Nat.gcd (fib m) (fib (k * m + r)) = Nat.gcd (fib m) (fib r) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul]
      rw [show k * m + m + r = (k * m + r) + m by omega]
      rw [fib_gcd_step_aux m (k * m + r) hm]
      exact ih

/-- Reduction of the second index modulo `m`:
`gcd (fib m) (fib n) = gcd (fib (n % m)) (fib m)` for `0 < m`. -/
theorem fib_gcd_mod (m n : Nat) (hm : 0 < m) :
    Nat.gcd (fib m) (fib n) = Nat.gcd (fib (n % m)) (fib m) := by
  have h := fib_gcd_mul_add m (n % m) (n / m) hm
  rw [show n / m * m + n % m = n by rw [Nat.mul_comm, Nat.div_add_mod]] at h
  rw [h]
  exact Nat.gcd_comm _ _

/-- If `m` divides `n`, then `fib m` divides `fib n`. -/
theorem fib_dvd_of_dvd (m n : Nat) (h : m ∣ n) : fib m ∣ fib n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 0 := Nat.eq_zero_of_zero_dvd h
    subst n
    simp [fib]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd h
    have hg := fib_gcd_mod m n hpos
    rw [hmod] at hg
    simp [fib] at hg
    exact (Nat.gcd_eq_left_iff_dvd).1 hg

/-- The main theorem: the gcd of two Fibonacci numbers is the Fibonacci number
indexed by the gcd of their indices. -/
theorem gcd_fibonacci (m n : Nat) :
    Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp [fib]
  | H1 m n hm ih =>
      rw [Nat.gcd_rec m n]
      rw [fib_gcd_mod m n hm]
      exact ih

/-- The identity in explicit universal form. -/
theorem gcd_fibonacci_forall :
    ∀ m n : Nat, Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n) :=
  gcd_fibonacci

/-! ## Executable edge-case checks

These instances exercise both boundary cases `m = 0` and `n = 0`, the reduction
step when the first index is larger than the second, and the divisibility
corollary.  They also confirm that the identity is not silently equal to a
nearby value. -/

example : Nat.gcd (fib 0) (fib 0) = fib (Nat.gcd 0 0) := by decide
example : Nat.gcd (fib 0) (fib 5) = fib (Nat.gcd 0 5) := by decide
example : Nat.gcd (fib 5) (fib 0) = fib (Nat.gcd 5 0) := by decide
example : Nat.gcd (fib 6) (fib 9) = fib (Nat.gcd 6 9) := by decide
example : Nat.gcd (fib 12) (fib 18) = fib (Nat.gcd 12 18) := by decide
example : Nat.gcd (fib 10) (fib 15) ≠ fib 1 := by decide
example : fib 10 ∣ fib 20 := by decide
example : ¬ fib 4 ∣ fib 10 := by decide

#print axioms gcd_fibonacci
#print axioms fib_dvd_of_dvd

/- Fail compilation if the main theorem depends on axioms beyond the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).  This
rejects unproven placeholders and locally declared nonstandard axioms. -/
open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``GcdFibonacci.gcd_fibonacci
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut unexpected := []
  for ax in axioms do
    unless allowed.contains ax do
      unexpected := ax :: unexpected
  unless unexpected.isEmpty do
    throwError m!"gcd_fibonacci depends on unexpected axioms: {unexpected}"

end GcdFibonacci
