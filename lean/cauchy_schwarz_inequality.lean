import Init
import Lean.Elab.Command

/-!
# The finite-dimensional Cauchy-Schwarz inequality

This file gives a self-contained, kernel-checked proof of the finite-sum
Cauchy-Schwarz inequality

  `(sum i in s, u i * v i)^2 <= (sum i in s, u i ^ 2) * (sum i in s, v i ^ 2)`

for an explicit list `s` of indices and integer-valued vectors `u` and `v`.
This is the integer kernel model of the real-vector statement; the offline Lean
gate provides `Init` but not Mathlib or `Real`, so the same nonnegative
discriminant argument is carried out using only the ordered-ring laws shared by
`Int` and the reals.  The local recursive sums are the core analogue of
Mathlib's `Finset.sum` over a finite index set.  The proof follows the discriminant argument: the weighted sum of
squares `sum i in s, (B * u i - C * v i)^2` is nonnegative, and expanding it
with `B = sum i in s, v i ^ 2` and `C = sum i in s, u i * v i` gives
`B * (B * A - C * C) >= 0`, where `A = sum i in s, u i ^ 2`.  When `B` is zero
every term `v i` is zero, so `C` is zero as well; otherwise monotonicity of
multiplication for positive integers divides out `B`.  The algebraic step is
the core analogue of the `nlinarith` discriminant calculation.

The development depends only on Lean's `Init` module, so it can be checked by
a plain `lean lean/cauchy_schwarz_inequality.lean` invocation.
-/

namespace CauchySchwarzInequality

/-- Sum of the squares `sum i in s, u i ^ 2`. -/
def sumSq : List Nat → (Nat → Int) → Int
  | [], _ => 0
  | i :: t, u => u i * u i + sumSq t u

/-- Inner product `sum i in s, u i * v i`. -/
def dot : List Nat → (Nat → Int) → (Nat → Int) → Int
  | [], _, _ => 0
  | i :: t, u, v => u i * v i + dot t u v

/-- Weighted sum of squared residuals `sum i in s, (B * u i - C * v i)^2`. -/
def weightedSq : List Nat → (Nat → Int) → (Nat → Int) → Int → Int → Int
  | [], _, _, _, _ => 0
  | i :: t, u, v, B, C =>
      (B * u i - C * v i) * (B * u i - C * v i)
        + weightedSq t u v B C

/-- A square of an integer is nonnegative. -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  have h := Int.sq_nonneg x
  grind

/-- The sum of squares is nonnegative. -/
theorem sumSq_nonneg : ∀ (s : List Nat) (u : Nat → Int), 0 ≤ sumSq s u
  | [], _ => by simp [sumSq]
  | i :: t, u => by
      simp only [sumSq]
      have hh : 0 ≤ u i * u i := sq_nonneg (u i)
      have ht : 0 ≤ sumSq t u := sumSq_nonneg t u
      exact Int.add_nonneg hh ht

/-- The weighted sum of squared residuals is nonnegative. -/
theorem weightedSq_nonneg : ∀ (s : List Nat) (u v : Nat → Int) (B C : Int),
    0 ≤ weightedSq s u v B C
  | [], _, _, _, _ => by simp [weightedSq]
  | i :: t, u, v, B, C => by
      simp only [weightedSq]
      have hh : 0 ≤ (B * u i - C * v i) * (B * u i - C * v i) :=
        sq_nonneg (B * u i - C * v i)
      have ht : 0 ≤ weightedSq t u v B C := weightedSq_nonneg t u v B C
      exact Int.add_nonneg hh ht

/-- Expanding the weighted square sum into the three elementary sums. -/
theorem weightedSq_expand : ∀ (s : List Nat) (u v : Nat → Int) (B C : Int),
    weightedSq s u v B C =
      B * B * sumSq s u - 2 * B * C * dot s u v + C * C * sumSq s v
  | [], _, _, _, _ => by simp [weightedSq, sumSq, dot]
  | i :: t, u, v, B, C => by
      simp only [weightedSq, sumSq, dot]
      have ih := weightedSq_expand t u v B C
      grind [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
             Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.sub_eq_add_neg,
             Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm,
             Int.add_left_comm]

/-- The key identity `sum (B u - C v)^2 = B (B A - C^2)` in discriminant form. -/
theorem weightedSq_identity (s : List Nat) (u v : Nat → Int) :
    weightedSq s u v (sumSq s v) (dot s u v) =
      sumSq s v * (sumSq s v * sumSq s u - dot s u v * dot s u v) := by
  have h := weightedSq_expand s u v (sumSq s v) (dot s u v)
  grind [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
         Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.sub_eq_add_neg,
         Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm,
         Int.add_left_comm]

/-- If the sum of the right squares is zero, every right coordinate is zero,
so the inner product is zero as well. -/
theorem dot_eq_zero_of_sumSq_eq_zero : ∀ (s : List Nat) (u v : Nat → Int),
    sumSq s v = 0 → dot s u v = 0
  | [], _, _, _ => by simp [dot]
  | i :: t, u, v, h => by
      simp only [sumSq] at h
      have hsq : 0 ≤ v i * v i := sq_nonneg (v i)
      have htail : 0 ≤ sumSq t v := sumSq_nonneg t v
      have hv_sq : v i * v i = 0 := by omega
      have ht_zero : sumSq t v = 0 := by omega
      have hv : v i = 0 := by
        rcases Int.mul_eq_zero.mp hv_sq with hzero | hzero
        · exact hzero
        · exact hzero
      have ht : dot t u v = 0 := dot_eq_zero_of_sumSq_eq_zero t u v ht_zero
      simp only [dot]
      rw [hv, ht]
      grind

/-- The finite-dimensional Cauchy-Schwarz inequality over an index list. -/
theorem cauchy_schwarz_inequality (s : List Nat) (u v : Nat → Int) :
    dot s u v * dot s u v ≤ sumSq s u * sumSq s v := by
  let B := sumSq s v
  let C := dot s u v
  let A := sumSq s u
  have hBnonneg : 0 ≤ B := sumSq_nonneg s v
  have hdiff : 0 ≤ weightedSq s u v B C := weightedSq_nonneg s u v B C
  have hid : weightedSq s u v B C = B * (B * A - C * C) := by
    simpa [A, B, C] using weightedSq_identity s u v
  have hprod : 0 ≤ B * (B * A - C * C) := by
    rw [← hid]
    exact hdiff
  by_cases hB : B = 0
  · have hC : C = 0 := by
      simpa [B, C] using
        dot_eq_zero_of_sumSq_eq_zero s u v (by simpa [B] using hB)
    have hAB : A * B = 0 := by rw [hB]; grind
    have hC2 : C * C = 0 := by rw [hC]; grind
    rw [hC2, hAB]
    exact Int.le_refl 0
  · have hBpos : 0 < B := by omega
    have hS : 0 ≤ B * A - C * C :=
      (Int.mul_nonneg_iff_of_pos_right hBpos).mp
        (by simpa [Int.mul_comm] using hprod)
    have hSC : C * C ≤ B * A := by omega
    calc
      C * C ≤ B * A := hSC
      _ = A * B := by grind

/-- Concrete sanity check for the sum of squares on the indices `0, 1, 2`. -/
example : sumSq [0, 1, 2] (fun i => (i : Int) + 1) = 14 := by native_decide

/-- Concrete sanity check for the inner product on the indices `0, 1, 2`. -/
example : dot [0, 1, 2] (fun i => (i : Int) + 1) (fun i => 2 * (i : Int) + 1) = 22 := by
  native_decide

/-- Equality is attained when the two vectors are parallel. -/
example : dot [0, 1, 2] (fun i => (i : Int) + 1) (fun i => 2 * ((i : Int) + 1)) =
    2 * sumSq [0, 1, 2] (fun i => (i : Int) + 1) := by native_decide

/-- The empty index list satisfies the inequality with both sides zero. -/
example : dot [] (fun i => (i : Int)) (fun i => (i : Int)) = 0 := by native_decide

#print axioms cauchy_schwarz_inequality

/- Fail compilation if the main theorem depends on axioms beyond the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).  This
rejects unproven placeholders and locally declared nonstandard axioms. -/
open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``CauchySchwarzInequality.cauchy_schwarz_inequality
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut unexpected := []
  for ax in axioms do
    unless allowed.contains ax do
      unexpected := ax :: unexpected
  unless unexpected.isEmpty do
    throwError m!"cauchy_schwarz_inequality depends on unexpected axioms: {unexpected}"

end CauchySchwarzInequality
