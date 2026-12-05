import Init

/-!
# Cauchy-Schwarz inequality for finite integer sequences

This file gives a self-contained, kernel-checked proof of the finite-sum
Cauchy-Schwarz inequality.  It uses only Lean 4's core library, so it can be
checked with a plain `lean lean/cauchy_schwarz.lean` invocation (no Mathlib).

A finite sequence is represented as a `List (Int × Int)`, where the pair at
position `i` is `(a i, b i)`.  Thus:

* `sumA ps` is the sum of the squares of the left coordinates,
* `sumB ps` is the sum of the squares of the right coordinates,
* `sumC ps` is the sum of the coordinatewise products.

The main theorem `cauchy_schwarz` proves
`(sumC ps) * (sumC ps) ≤ sumA ps * sumB ps`.

The proof avoids division.  Writing `A = sumA ps`, `B = sumB ps`, and
`C = sumC ps`, it expands the nonnegative sum
`∑ i, (B * a i - C * b i)^2` and obtains
`B * (B * A - C * C) ≥ 0`.  If `B = 0` then every `b i` is zero and hence
`C = 0`; otherwise dividing by the positive integer `B` is just an
application of monotonicity of multiplication on `Int`.
-/

namespace CauchySchwarz

/-- Sum of the squares of the left coordinates. -/
def sumA : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: t => a * a + sumA t

/-- Sum of the squares of the right coordinates. -/
def sumB : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: t => b * b + sumB t

/-- Sum of the coordinatewise products. -/
def sumC : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: t => a * b + sumC t

/-- The weighted sum of squares `∑ i, (B * a i - C * b i)^2`. -/
def diffNorm (B C : Int) : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: t => (B * a - C * b) * (B * a - C * b) + diffNorm B C t

theorem sumA_nonneg : ∀ ps : List (Int × Int), 0 ≤ sumA ps
  | [] => by simp [sumA]
  | (a, _) :: t => by
      simp only [sumA]
      have ha : 0 ≤ a * a := by
        have h := Int.sq_nonneg a
        grind
      have ht : 0 ≤ sumA t := sumA_nonneg t
      exact Int.add_nonneg ha ht

theorem sumB_nonneg : ∀ ps : List (Int × Int), 0 ≤ sumB ps
  | [] => by simp [sumB]
  | (_, b) :: t => by
      simp only [sumB]
      have hb : 0 ≤ b * b := by
        have h := Int.sq_nonneg b
        grind
      have ht : 0 ≤ sumB t := sumB_nonneg t
      exact Int.add_nonneg hb ht

theorem diffNorm_nonneg : ∀ (B C : Int) (ps : List (Int × Int)),
    0 ≤ diffNorm B C ps
  | B, C, [] => by simp [diffNorm]
  | B, C, (a, b) :: t => by
      simp only [diffNorm]
      have hd : 0 ≤ (B * a - C * b) * (B * a - C * b) := by
        have h := Int.sq_nonneg (B * a - C * b)
        grind
      have ht : 0 ≤ diffNorm B C t := diffNorm_nonneg B C t
      exact Int.add_nonneg hd ht

/-- Expand the weighted square sum into the three elementary sums. -/
theorem diffNorm_expand (B C : Int) : ∀ ps : List (Int × Int),
    diffNorm B C ps =
      B * B * sumA ps - 2 * B * C * sumC ps + C * C * sumB ps
  | [] => by simp [diffNorm, sumA, sumB, sumC]
  | (a, b) :: t => by
      simp only [diffNorm, sumA, sumB, sumC]
      have ih := diffNorm_expand B C t
      grind [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
             Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.sub_eq_add_neg,
             Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm,
             Int.add_left_comm]

/-- The key identity `∑ (B aᵢ - C bᵢ)^2 = B (B A - C²)`. -/
theorem diffNorm_identity : ∀ ps : List (Int × Int),
    diffNorm (sumB ps) (sumC ps) ps =
      sumB ps * (sumB ps * sumA ps - sumC ps * sumC ps)
  | [] => by simp [diffNorm, sumA, sumB, sumC]
  | (a, b) :: t => by
      have h := diffNorm_expand (sumB ((a, b) :: t)) (sumC ((a, b) :: t))
        ((a, b) :: t)
      grind [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
             Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.sub_eq_add_neg,
             Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm,
             Int.add_left_comm]

/-- If the sum of the right squares is zero, every right coordinate is zero,
so the inner product is zero as well. -/
theorem sumC_eq_zero_of_sumB_eq_zero : ∀ ps : List (Int × Int),
    sumB ps = 0 → sumC ps = 0
  | [] => by simp [sumC]
  | (a, b) :: t => by
      intro h
      simp only [sumB] at h
      have hb_nonneg : 0 ≤ b * b := by
        have hh := Int.sq_nonneg b
        grind
      have ht_nonneg : 0 ≤ sumB t := sumB_nonneg t
      have hb_zero : b * b = 0 := by omega
      have ht_zero : sumB t = 0 := by omega
      have hb : b = 0 := by
        rcases Int.mul_eq_zero.mp hb_zero with h | h
        · exact h
        · exact h
      have ht : sumC t = 0 := sumC_eq_zero_of_sumB_eq_zero t ht_zero
      simp only [sumC]
      rw [hb, ht]
      grind

/-- The finite-sum Cauchy-Schwarz inequality for integer sequences. -/
theorem cauchy_schwarz (ps : List (Int × Int)) :
    sumC ps * sumC ps ≤ sumA ps * sumB ps := by
  let B := sumB ps
  let C := sumC ps
  let A := sumA ps
  have hBnonneg : 0 ≤ B := sumB_nonneg ps
  have hdiff : 0 ≤ diffNorm B C ps := diffNorm_nonneg B C ps
  have hid : diffNorm B C ps = B * (B * A - C * C) := by
    simpa [A, B, C] using diffNorm_identity ps
  have hprod : 0 ≤ B * (B * A - C * C) := by
    rw [← hid]
    exact hdiff
  by_cases hB : B = 0
  · have hC : C = 0 := by
      simpa [B, C] using sumC_eq_zero_of_sumB_eq_zero ps (by simpa [B] using hB)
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

end CauchySchwarz
