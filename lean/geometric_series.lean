import Init
import Init.Omega
import Lean.Elab.Command

/-!
# Finite Geometric Series

This file is a self-contained, kernel-checked Lean 4 development of the finite
geometric series identity

  `(q - 1) * sum_{i=0}^{n-1} q^i = q^n - 1`

together with the usual ratio form

  `sum_{i=0}^{n-1} q^i = (q^n - 1) / (q - 1)`  when `q != 1`.

The statement is proved for an arbitrary commutative ring (the class `CommRing`
below) and for an arbitrary field (the class `Field` below), so it applies to
`Int`, `Rat`, and any other instance without reproving the algebra.  The finite
sum is the recursive range sum `geomSum`, and the proof is a telescoping
induction on `n`; the successor step uses `geomSum_succ`, distributivity, and
the auxiliary identity `(q - 1) * q^n = q^(n+1) - q^n`.

The development only imports `Init`, so it is checked by a plain
`lean lean/geometric_series.lean` invocation.  The Mathlib counterpart uses
`Finset.range`, `Finset.sum`, `Finset.mul_sum`, `Finset.sum_range_succ`,
`pow_succ`, and `field_simp`/`ring`; the Redblue translator mirrors those
reusable finite-sum and power steps in `modules/GeometricSeries.rb`.
-/

namespace GeometricSeries

/-- A commutative ring bundled as a type class, with exactly the laws used by
the geometric-series development. -/
class CommRing (R : Type) extends Add R, Mul R, Neg R, Sub R, Zero R, One R, HPow R Nat R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  zero_add : ∀ a : R, 0 + a = a
  neg_add_cancel : ∀ a : R, -a + a = 0
  add_neg_cancel : ∀ a : R, a + -a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_zero : ∀ a : R, a * 0 = 0
  neg_mul : ∀ a b : R, -a * b = -(a * b)
  pow_zero : ∀ a : R, a ^ 0 = 1
  pow_succ : ∀ (a : R) (n : Nat), a ^ (n + 1) = a ^ n * a

/-- A field bundled as a type class: a commutative ring with inverses, division,
and the inverse law used for the ratio form. -/
class Field (R : Type) extends CommRing R, Inv R, Div R where
  div_eq_mul_inv : ∀ a b : R, a / b = a * b⁻¹
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * a⁻¹ = 1

variable {R : Type} [CR : CommRing R]

/-- The finite geometric sum `sum_{i=0}^{n-1} q^i`, defined by recursion over the
range index.  It is the Redblue mirror of a `Finset.range` sum. -/
def geomSum (q : R) : Nat → R
  | 0 => 0
  | n + 1 => geomSum q n + q ^ n

/-- Exposing the final term of the range sum is the `Finset.sum_range_succ`
step of the telescoping induction. -/
theorem geomSum_succ (q : R) (n : Nat) :
    geomSum q (n + 1) = geomSum q n + q ^ n := rfl

/-- The power recurrence `q^(n+1) = q^n * q`, re-exported for the translator. -/
theorem pow_succ_reusable (q : R) (n : Nat) :
    q ^ (n + 1) = q ^ n * q := CR.pow_succ q n

/-- Moving a negated term past an adjacent summand. -/
theorem add_add_neg_cancel (a b : R) : a + (b + -a) = b := by
  rw [CR.add_comm a (b + -a)]
  rw [CR.add_assoc b (-a) a]
  rw [CR.neg_add_cancel]
  rw [CR.add_zero]

/-- Cancelling the subtracted term against its added copy. -/
theorem sub_add_cancel (a b : R) : a - b + b = a := by
  rw [CR.sub_eq_add_neg a b]
  rw [CR.add_assoc a (-b) b]
  rw [CR.neg_add_cancel b]
  rw [CR.add_zero]

/-- The telescoping rearrangement `(a - 1) + (b - a) = b - 1`. -/
theorem sub_one_add_sub (a b : R) : (a - 1) + (b - a) = b - 1 := by
  have h : (a - 1) + (b - a) = (a + (b + -a)) + -1 := by
    rw [CR.sub_eq_add_neg a 1]
    rw [CR.sub_eq_add_neg b a]
    rw [CR.add_assoc a (-1) (b + -a)]
    rw [CR.add_comm (-1) (b + -a)]
    rw [← CR.add_assoc a (b + -a) (-1)]
  rw [h]
  rw [add_add_neg_cancel a b]
  rw [← CR.sub_eq_add_neg b 1]

/-- The closed form of the final geometric term in a commutative ring. -/
theorem sub_one_mul_pow (q : R) (n : Nat) :
    (q - 1) * q ^ n = q ^ (n + 1) - q ^ n := by
  rw [CR.pow_succ]
  rw [CR.mul_comm (q ^ n) q]
  rw [CR.sub_eq_add_neg q 1]
  rw [CR.add_mul]
  rw [CR.neg_mul]
  rw [CR.one_mul]
  rw [← CR.sub_eq_add_neg (q * q ^ n) (q ^ n)]

/-- Telescoping induction for the geometric sum in a commutative ring. -/
theorem geomSum_mul (q : R) (n : Nat) :
    (q - 1) * geomSum q n = q ^ n - 1 := by
  induction n with
  | zero =>
      rw [geomSum, CR.mul_zero, CR.pow_zero]
      rw [CR.sub_eq_add_neg]
      rw [CR.add_neg_cancel]
  | succ n ih =>
      rw [geomSum, CR.mul_add, ih, sub_one_mul_pow]
      exact sub_one_add_sub (q ^ n) (q ^ (n + 1))

/-- The finite geometric series formula for a commutative ring:
`(q - 1) * (1 + q + ... + q^(n-1)) = q^n - 1`. -/
theorem geometric_series (q : R) (n : Nat) :
    (q - 1) * geomSum q n = q ^ n - 1 := geomSum_mul q n

/-- The same formula under the nondegeneracy hypothesis `q != 1`.  The main
identity does not need this hypothesis, but including it records the hypothesis
stated by the geometric-series application. -/
theorem geometric_series_ne_one (q : R) (n : Nat) (_hq : q ≠ 1) :
    (q - 1) * geomSum q n = q ^ n - 1 := geomSum_mul q n

/-- The formula stated in explicit universal form. -/
theorem geometric_series_forall :
    ∀ (q : R) (n : Nat), (q - 1) * geomSum q n = q ^ n - 1 :=
  fun q n => geometric_series q n

variable {F : Type} [FR : Field F]

/-- Division by a nonzero element undoes multiplication by it. -/
theorem eq_div_of_mul_eq {a b c : F} (hc : c ≠ 0) (h : a * c = b) :
    a = b / c := by
  rw [FR.div_eq_mul_inv]
  rw [← h]
  rw [FR.mul_assoc]
  rw [FR.mul_inv_cancel c hc]
  rw [FR.mul_one]

/-- The usual ratio form of the finite geometric series, valid in a field when
`q - 1 != 0`. -/
theorem geometric_series_ratio (q : F) (n : Nat) (hq : q - 1 ≠ 0) :
    geomSum q n = (q ^ n - 1) / (q - 1) := by
  apply eq_div_of_mul_eq hq
  rw [FR.mul_comm]
  exact geomSum_mul q n

/-- The ratio form with the equivalent hypothesis `q != 1`. -/
theorem geometric_series_ratio_ne_one (q : F) (n : Nat) (hq : q ≠ 1) :
    geomSum q n = (q ^ n - 1) / (q - 1) := by
  apply geometric_series_ratio q n
  intro h
  apply hq
  have h1 : q - 1 + 1 = 0 + 1 := by rw [h]
  rw [sub_add_cancel, FR.zero_add] at h1
  exact h1

/-- The integers are a commutative ring for the generic development. -/
instance : CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  neg_add_cancel := by intro a; omega
  add_neg_cancel := by intro a; omega
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg
  add_mul := Int.add_mul
  mul_add := Int.mul_add
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_zero := Int.mul_zero
  neg_mul := Int.neg_mul
  pow_zero := Int.pow_zero
  pow_succ := Int.pow_succ

/-- The rational numbers are a field for the generic development. -/
instance : Field Rat where
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_zero := Rat.add_zero
  zero_add := Rat.zero_add
  neg_add_cancel := Rat.neg_add_cancel
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  add_mul := Rat.add_mul
  mul_add := Rat.mul_add
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  mul_zero := Rat.mul_zero
  neg_mul := Rat.neg_mul
  pow_zero := Rat.pow_zero
  pow_succ := Rat.pow_succ
  div_eq_mul_inv := Rat.div_def
  mul_inv_cancel := Rat.mul_inv_cancel

/-- Concrete integer corollary: the identity holds in `Int`. -/
theorem geometric_series_int (q : Int) (n : Nat) :
    (q - 1) * geomSum q n = q ^ n - 1 := geometric_series q n

/-- Concrete rational ratio corollary: the identity holds in the field `Rat`. -/
theorem geometric_series_rat (q : Rat) (n : Nat) (hq : q ≠ 1) :
    geomSum q n = (q ^ n - 1) / (q - 1) :=
  geometric_series_ratio_ne_one q n hq

/-! ## Executable edge-case checks -/

example : geomSum (2 : Int) 0 = 0 := by decide
example : geomSum (2 : Int) 1 = 1 := by decide
example : geomSum (2 : Int) 2 = 3 := by decide
example : geomSum (2 : Int) 3 = 7 := by decide
example : geomSum (2 : Int) 5 = 31 := by decide
example : geomSum (2 : Int) 3 ≠ 8 := by decide
example : ((2 : Int) - 1) * geomSum (2 : Int) 3 = (2 : Int) ^ 3 - 1 := by decide
example : (3 : Int) ^ 4 - 1 = 80 := by decide

#print axioms geometric_series
#print axioms geometric_series_ratio
#print axioms geometric_series_int
#print axioms geometric_series_rat

/- Fail compilation if any exported geometric-series theorem depends on axioms
beyond the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).  This rejects locally declared nonstandard axioms as well as
unproven placeholders. -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``GeometricSeries.geometric_series,
     ``GeometricSeries.geometric_series_ratio,
     ``GeometricSeries.geometric_series_ratio_ne_one,
     ``GeometricSeries.geometric_series_int,
     ``GeometricSeries.geometric_series_rat]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"

end GeometricSeries
