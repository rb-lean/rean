import Init
import Init.Omega
import Lean.Elab.Command

/-!
# Legendre's Formula for the Prime Valuation of Factorials

For a prime `p` and a natural number `n`, Legendre's formula states that the
`p`-adic valuation of `n!` is the finite sum

  `∑_{k ≥ 1} ⌊n / p^k⌋`.

The sum is finite because `p^k > n` once `k` is at least `n` (for `p ≥ 2`), so
we truncate it at `k = 0, …, n - 1`:

  `∑_{k = 0}^{n - 1} ⌊n / p^(k + 1)⌋`.

The proof is by induction on `n`.  In the successor step, the finite sums for
`n + 1` and `n` are compared term by term.  For each `k`, the division lemma
`Nat.succ_div` gives

  `(n + 1) / p^(k + 1) = n / p^(k + 1) + (if p^(k + 1) ∣ n + 1 then 1 else 0)`,

and the extra term at `k = n` vanishes since `p^(n + 1) > n + 1`.  The sum of the
indicator terms is precisely the `p`-adic valuation of `n + 1`, so the
valuation of `(n + 1)! = (n + 1) * n!` increases by exactly that amount.

The Redblue companion files are `theorems/legendre_formula.rb`,
`modules/LegendreFormula.rb`, and `tests/legendre_formula_test.rb`.
-/

namespace LegendreFormula

/-- A self-contained primality predicate: `p` is at least two and its only
positive divisors are `1` and `p`. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- The ordinary factorial, defined by the standard recursion. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The `p`-adic valuation of a single natural number, expressed as the number
of positive powers `p^(k + 1)` that divide it.  The range is truncated at `m`;
this is exact because `p^(k + 1) > m` whenever `k ≥ m` and `p ≥ 2`. -/
def padicVal (p m : Nat) : Nat :=
  ((List.range m).map (fun k => if p ^ (k + 1) ∣ m then 1 else 0)).sum

/-- The `p`-adic valuation of `n!`, obtained by adding the valuations of the
factors `1, 2, …, n`. -/
def factorialVal (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => factorialVal p n + padicVal p (n + 1)

/-- The truncated Legendre sum `∑_{k = 0}^{n - 1} ⌊n / p^(k + 1)⌋`, i.e. the
finite version of `∑_{k ≥ 1} ⌊n / p^k⌋`. -/
def legendreSum (p n : Nat) : Nat :=
  ((List.range n).map (fun k => n / p ^ (k + 1))).sum

/-- Pointwise addition commutes with a list sum. -/
theorem sum_map_add (f g : Nat → Nat) (l : List Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons h t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

/-- The inductive step of Legendre's formula: passing from `n` to `n + 1`
adds exactly the `p`-adic valuation of `n + 1` to the truncated sum. -/
theorem legendreSum_succ (p n : Nat) (hp : 2 ≤ p) :
    legendreSum p (n + 1) = legendreSum p n + padicVal p (n + 1) := by
  unfold legendreSum padicVal
  have hpow : n + 1 < p ^ (n + 1) := Nat.lt_pow_self (by omega)
  have hterm : (n + 1) / p ^ (n + 1) = 0 := Nat.div_eq_of_lt hpow
  have hind : ¬ (p ^ (n + 1) ∣ n + 1) := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  simp only [List.range_succ, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hterm, hind, ite_false]
  have hcongr : (List.map (fun k => (n + 1) / p ^ (k + 1)) (List.range n))
      = List.map
          (fun k => n / p ^ (k + 1) + (if p ^ (k + 1) ∣ n + 1 then 1 else 0))
          (List.range n) := by
    apply List.map_congr_left
    intro k _
    exact Nat.succ_div
  rw [hcongr, sum_map_add]
  omega

/-- Legendre's formula: the `p`-adic valuation of `n!` equals the truncated
sum of floors `∑_{k = 0}^{n - 1} ⌊n / p^(k + 1)⌋`, for every `p ≥ 2`. -/
theorem legendre_formula_of_two_le (p n : Nat) (hp : 2 ≤ p) :
    factorialVal p n = legendreSum p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change factorialVal p n + padicVal p (n + 1) = legendreSum p (n + 1)
      rw [ih, legendreSum_succ p n hp]

/-- Legendre's formula for a prime `p`: the `p`-adic valuation of `n!` equals
the truncated valuation sum `∑_{k = 0}^{n - 1} ⌊n / p^(k + 1)⌋`. -/
theorem legendre_formula (p n : Nat) (hp : Prime p) :
    factorialVal p n = legendreSum p n :=
  legendre_formula_of_two_le p n hp.1

/-- Alias emphasising that the statement is specialised to a prime `p`. -/
theorem legendre_formula_prime (p n : Nat) (hp : Prime p) :
    factorialVal p n = legendreSum p n :=
  legendre_formula p n hp

/-- The recursive valuation step is definitional. -/
theorem factorialVal_succ (p n : Nat) :
    factorialVal p (n + 1) = factorialVal p n + padicVal p (n + 1) := rfl

/-- The factorial valuation of `0! = 1` is zero. -/
theorem factorialVal_zero (p : Nat) : factorialVal p 0 = 0 := rfl

/-- The truncated Legendre sum for `n = 0` is empty. -/
theorem legendreSum_zero (p : Nat) : legendreSum p 0 = 0 := rfl

/-! ## Concrete edge-case checks -/

example : factorial 0 = 1 := by decide
example : factorial 5 = 120 := by decide
example : padicVal 2 0 = 0 := by decide
example : padicVal 2 2 = 1 := by decide
example : factorialVal 2 2 = 1 := by decide
example : legendreSum 2 2 = 1 := by decide
example : factorialVal 2 3 = 1 := by decide
example : legendreSum 2 3 = 1 := by decide
example : factorialVal 2 4 = 3 := by decide
example : legendreSum 2 4 = 3 := by decide
example : factorialVal 2 5 = 3 := by decide
example : legendreSum 2 5 = 3 := by decide
example : factorialVal 2 7 = 4 := by decide
example : legendreSum 2 7 = 4 := by decide
example : factorialVal 2 8 = 7 := by decide
example : legendreSum 2 8 = 7 := by decide
example : factorialVal 2 9 = 7 := by decide
example : legendreSum 2 9 = 7 := by decide
example : factorialVal 2 10 ≠ 6 := by decide
example : legendreSum 2 10 ≠ 6 := by decide
example : factorialVal 3 9 ≠ 3 := by decide
example : legendreSum 3 9 ≠ 3 := by decide
example : padicVal 2 1 = 0 := by decide
example : padicVal 2 8 = 3 := by decide
example : padicVal 2 12 = 2 := by decide
example : factorialVal 2 0 = 0 := by decide
example : legendreSum 2 0 = 0 := by decide
example : factorialVal 3 0 = 0 := by decide
example : legendreSum 3 0 = 0 := by decide
example : factorialVal 2 1 = 0 := by decide
example : legendreSum 2 1 = 0 := by decide
example : factorialVal 2 6 = 4 := by decide
example : legendreSum 2 6 = 4 := by decide
example : factorialVal 2 10 = 8 := by decide
example : legendreSum 2 10 = 8 := by decide
example : factorialVal 3 10 = 4 := by decide
example : legendreSum 3 10 = 4 := by decide
example : factorialVal 5 20 = 4 := by decide
example : legendreSum 5 20 = 4 := by decide
example : factorialVal 2 10 ≠ 7 := by decide
example : legendreSum 2 10 ≠ 9 := by decide
example : factorialVal 2 6 ≠ 3 := by decide
example : legendreSum 2 6 ≠ 5 := by decide

#print axioms legendre_formula

/- Fail compilation if the main theorem depends on axioms beyond the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).  This
rejects unproven placeholders and locally declared nonstandard axioms. -/
open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``LegendreFormula.legendre_formula
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut unexpected := []
  for ax in axioms do
    unless allowed.contains ax do
      unexpected := ax :: unexpected
  unless unexpected.isEmpty do
    throwError m!"legendre_formula depends on unexpected axioms: {unexpected}"

end LegendreFormula
