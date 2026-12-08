import Init.Data.Nat.Gcd
import Init.Data.Int.Gcd
import Init.Data.Int.DivMod.Lemmas
import Init.Omega
import Init.Grind
import Lean.Elab.Command

/-!
# The Chinese Remainder Theorem for Coprime Moduli

This file contains a self-contained, kernel-checked proof of the constructive
Chinese Remainder Theorem for natural numbers.  It uses only Lean 4's core
library: Bezout's identity is proved from the Euclidean algorithm, and the
resulting integer solution is reduced to a natural number modulo the product
`m * n`.

For coprime moduli `m` and `n`, every pair of residues `a` and `b` has a
simultaneous solution:

`∃ x : Nat, x % m = a % m ∧ x % n = b % n`.

If `m * u + n * v = 1` is a Bezout identity, the witness is built as

`X = a * n * v + b * m * u`,  `x = X % (m * n)`.

Then `X - a = m * (b * u - a * u)` and `X - b = n * (a * v - b * v)`, so the
two required congruences hold.  The theorem `chinese_remainder_coprime_unique`
proves that any two simultaneous solutions agree modulo `m * n`.

The Redblue companion files are `theorems/chinese_remainder_coprime.rb`,
`modules/ChineseRemainderCoprime.rb`, and
`tests/chinese_remainder_coprime_test.rb`.
-/

namespace ChineseRemainderCoprime

/-- Cast a comparison of integer remainders back to a comparison of natural
number remainders.  Both integers are assumed nonnegative so that `toNat`
commutes with the cast. -/
theorem nat_mod_eq_of_int_emod_eq {n : Nat} {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x % (n : Int) = y % (n : Int)) : x.toNat % n = y.toNat % n := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  exact h

/-- Bezout's identity for coprime natural numbers, with integer coefficients.

The proof follows the Euclidean algorithm via `Nat.gcd.induction`.  At each
recursive step `n = (n % m) + m * (n / m)` lets us transport a solution for
`(n % m, m)` to one for `(m, n)`. -/
theorem bezout (m n : Nat) (h : Nat.gcd m n = 1) :
    ∃ u v : Int, (m : Int) * u + (n : Int) * v = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n =>
      rw [Nat.gcd_zero_left] at h
      subst n
      exact ⟨0, 1, by simp⟩
  | H1 m n hm ih =>
      have hrec : Nat.gcd (n % m) m = 1 := by
        rw [Nat.gcd_rec] at h
        exact h
      obtain ⟨u, v, huv⟩ := ih hrec
      refine ⟨v - ((n / m : Nat) : Int) * u, u, ?_⟩
      have hdiv : ((n % m : Nat) : Int) + (m : Int) * ((n / m : Nat) : Int) = (n : Int) := by
        have := Nat.mod_add_div n m
        exact_mod_cast this
      rw [Int.mul_sub, ← hdiv, Int.add_mul, Int.mul_assoc]
      omega

/-- The constructive witness for the Chinese Remainder Theorem.

Given a Bezout identity `m * u + n * v = 1`, combine the two residues with
both coefficients and reduce modulo the product `m * n`. -/
def crtCoprimeWitness (m n a b : Nat) (u v : Int) : Nat :=
  let X : Int := (a : Int) * (n : Int) * v + (b : Int) * (m : Int) * u
  (X % ((m : Int) * (n : Int))).toNat

/-- The Chinese Remainder Theorem, constructive form, for coprime moduli.

If `m` and `n` are coprime, then for arbitrary residues `a` and `b` there is a
natural number `x` congruent to `a` modulo `m` and to `b` modulo `n`.  The
witness `crtCoprimeWitness m n a b u v` is built from the Bezout coefficients. -/
theorem chinese_remainder_coprime {m n a b : Nat} (h : Nat.Coprime m n) :
    ∃ x : Nat, x % m = a % m ∧ x % n = b % n := by
  have hg : Nat.gcd m n = 1 := h
  by_cases hm0 : m = 0
  · subst m
    have hn : n = 1 := by simpa using hg
    subst n
    exact ⟨a, by simp [Nat.mod_one]⟩
  · by_cases hn0 : n = 0
    · subst n
      have hm : m = 1 := by simpa using hg
      subst m
      exact ⟨b, by simp [Nat.mod_one]⟩
    · obtain ⟨u, v, huv⟩ := bezout m n hg
      let X : Int := (a : Int) * (n : Int) * v + (b : Int) * (m : Int) * u
      let N : Nat := m * n
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hNpos : 0 < N := Nat.mul_pos hmpos hnpos
      have hNne : (N : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hNpos)
      have hx0 : 0 ≤ X % (N : Int) := Int.emod_nonneg X hNne
      refine ⟨crtCoprimeWitness m n a b u v, ?_, ?_⟩
      · have hxdef : crtCoprimeWitness m n a b u v = (X % (N : Int)).toNat := by
          simp [crtCoprimeWitness, X, N]
        have hdvdm : (m : Int) ∣ (N : Int) := by
          refine ⟨(n : Int), ?_⟩
          simp [N, Int.natCast_mul]
        have h1 : (X % (N : Int)) % (m : Int) = X % (m : Int) :=
          Int.emod_emod_of_dvd (n := X) hdvdm
        have hXsub : X - (a : Int) = (m : Int) * ((b : Int) * u - (a : Int) * u) := by
          simp only [X]
          grind
        have hdvd : (m : Int) ∣ X - (a : Int) := ⟨_, hXsub⟩
        have hz : (X - (a : Int)) % (m : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd
        have h2 : X % (m : Int) = (a : Int) % (m : Int) :=
          (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 hz
        have hmain : (X % (N : Int)) % (m : Int) = (a : Int) % (m : Int) := by
          rw [h1, h2]
        have hcast : ((crtCoprimeWitness m n a b u v : Nat) : Int) = X % (N : Int) := by
          rw [hxdef]
          exact Int.toNat_of_nonneg hx0
        have hxint : ((crtCoprimeWitness m n a b u v : Nat) : Int) % (m : Int) =
            (a : Int) % (m : Int) := by
          rw [hcast, hmain]
        apply nat_mod_eq_of_int_emod_eq
            (x := ((crtCoprimeWitness m n a b u v : Nat) : Int)) (y := (a : Int))
        · exact Int.natCast_nonneg _
        · exact Int.natCast_nonneg a
        · exact hxint
      · have hxdef : crtCoprimeWitness m n a b u v = (X % (N : Int)).toNat := by
          simp [crtCoprimeWitness, X, N]
        have hdvdN : (n : Int) ∣ (N : Int) := by
          refine ⟨(m : Int), ?_⟩
          simp [N, Int.natCast_mul, Int.mul_comm]
        have h1 : (X % (N : Int)) % (n : Int) = X % (n : Int) :=
          Int.emod_emod_of_dvd (n := X) hdvdN
        have hXsub : X - (b : Int) = (n : Int) * ((a : Int) * v - (b : Int) * v) := by
          simp only [X]
          grind
        have hdvd : (n : Int) ∣ X - (b : Int) := ⟨_, hXsub⟩
        have hz : (X - (b : Int)) % (n : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd
        have h2 : X % (n : Int) = (b : Int) % (n : Int) :=
          (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 hz
        have hmain : (X % (N : Int)) % (n : Int) = (b : Int) % (n : Int) := by
          rw [h1, h2]
        have hcast : ((crtCoprimeWitness m n a b u v : Nat) : Int) = X % (N : Int) := by
          rw [hxdef]
          exact Int.toNat_of_nonneg hx0
        have hxint : ((crtCoprimeWitness m n a b u v : Nat) : Int) % (n : Int) =
            (b : Int) % (n : Int) := by
          rw [hcast, hmain]
        apply nat_mod_eq_of_int_emod_eq
            (x := ((crtCoprimeWitness m n a b u v : Nat) : Int)) (y := (b : Int))
        · exact Int.natCast_nonneg _
        · exact Int.natCast_nonneg b
        · exact hxint

/-- Uniqueness of the Chinese Remainder Theorem solution modulo `m * n`.

For coprime moduli `m` and `n`, any two natural numbers satisfying the same
pair of congruence constraints are congruent modulo the product `m * n`. -/
theorem chinese_remainder_coprime_unique {m n a b x y : Nat} (h : Nat.Coprime m n)
    (hx : x % m = a % m ∧ x % n = b % n)
    (hy : y % m = a % m ∧ y % n = b % n) :
    x % (m * n) = y % (m * n) := by
  have hg : Nat.gcd m n = 1 := h
  have hm_eq : (x : Int) % (m : Int) = (y : Int) % (m : Int) := by
    rw [← Int.natCast_emod x m, ← Int.natCast_emod y m]
    rw [hx.1, hy.1]
  have hn_eq : (x : Int) % (n : Int) = (y : Int) % (n : Int) := by
    rw [← Int.natCast_emod x n, ← Int.natCast_emod y n]
    rw [hx.2, hy.2]
  have hm_dvd : (m : Int) ∣ ((x : Int) - (y : Int)) :=
    Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hm_eq)
  have hn_dvd : (n : Int) ∣ ((x : Int) - (y : Int)) :=
    Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hn_eq)
  obtain ⟨c, hc⟩ := hm_dvd
  obtain ⟨d, hd⟩ := hn_dvd
  obtain ⟨u, v, huv⟩ := bezout m n hg
  have hprod : ((m : Int) * (n : Int)) ∣ ((x : Int) - (y : Int)) := by
    refine ⟨d * u + c * v, ?_⟩
    grind
  have hint : (x : Int) % ((m : Int) * (n : Int)) =
      (y : Int) % ((m : Int) * (n : Int)) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.emod_eq_zero_of_dvd hprod
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul]
  exact hint

/-! ## Executable witness checks -/

example : crtCoprimeWitness 3 5 2 3 2 (-1) = 8 := by decide
example : crtCoprimeWitness 3 5 2 3 2 (-1) % 3 = 2 := by decide
example : crtCoprimeWitness 3 5 2 3 2 (-1) % 5 = 3 := by decide
example : crtCoprimeWitness 3 5 2 3 2 (-1) ≠ 9 := by decide
example : crtCoprimeWitness 4 9 1 7 (-2) 1 = 25 := by decide
example : crtCoprimeWitness 4 9 1 7 (-2) 1 % 4 = 1 := by decide
example : crtCoprimeWitness 4 9 1 7 (-2) 1 % 9 = 7 := by decide

#check chinese_remainder_coprime
#check chinese_remainder_coprime_unique
#print axioms chinese_remainder_coprime
#print axioms chinese_remainder_coprime_unique

/- Fail compilation if any exported theorem depends on axioms beyond the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``ChineseRemainderCoprime.chinese_remainder_coprime,
     ``ChineseRemainderCoprime.chinese_remainder_coprime_unique,
     ``ChineseRemainderCoprime.bezout]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"

end ChineseRemainderCoprime
