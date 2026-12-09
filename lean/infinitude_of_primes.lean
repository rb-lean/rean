import Init
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Omega
import Lean.Elab.Command

/-!
# Euclid's Infinitude of Primes

This file gives a self-contained, kernel-checked proof that for every natural
number `n` there is a prime `p` with `n < p`.  In other words, there are
infinitely many primes.

Lean 4's core library provides neither a factorial nor a `Nat.Prime` predicate,
so both are defined locally.  A natural number `p` is prime exactly when
`2 ≤ p` and its only positive divisors are `1` and `p`.

The proof follows Euclid's classical strategy.  Given `n`, form the candidate
`N = n! + 1`.  Since `N ≥ 2`, a strong induction on the size of a number shows
that `N` has a prime divisor `p`.  If `p ≤ n` then `p` divides `n!`; but `p`
also divides `n! + 1`, so `p` divides their difference `1`, forcing `p = 1`.
This contradicts `2 ≤ p`, hence `n < p`.

The Redblue companion files are `theorems/infinitude_of_primes.rb`,
`modules/InfinitudeOfPrimes.rb`, and
`tests/infinitude_of_primes_test.rb`.
-/

namespace Nat

/-- A natural number `p` is prime when it is at least two and its only positive
divisors are `1` and `p`. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

end Nat

namespace InfinitudeOfPrimes

open Nat

/-- The factorial, defined locally because Lean 4's core prelude does not
provide `Nat.factorial`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Every factorial is positive. -/
theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => by
      have h := fact_pos n
      exact Nat.mul_pos (Nat.succ_pos n) h

/-- A positive number not exceeding `n` divides `n!`. -/
theorem dvd_fact : ∀ {p n : Nat}, 0 < p → p ≤ n → p ∣ fact n := by
  intro p n
  induction n with
  | zero =>
      intro hp hle
      omega
  | succ k ih =>
      intro hp hle
      by_cases hpk : p ≤ k
      · exact Nat.dvd_mul_left_of_dvd (ih hp hpk) (k + 1)
      · have hpeq : p = k + 1 := by omega
        subst hpeq
        exact ⟨fact k, rfl⟩

/-- Every number at least two has a prime divisor, proved by strong induction
on the size of the number. -/
theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p : Nat, Nat.Prime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm
      by_cases hprime : Nat.Prime m
      · exact ⟨m, hprime, Nat.dvd_refl m⟩
      · have hnotall : ¬ (∀ d : Nat, d ∣ m → d = 1 ∨ d = m) := by
          intro hall
          exact hprime ⟨hm, hall⟩
        rcases Classical.not_forall.mp hnotall with ⟨d, hd⟩
        by_cases hdm : d ∣ m
        · have hne : ¬ (d = 1 ∨ d = m) := fun hor => hd (fun _ => hor)
          have hdm' : d ≠ m := fun h => hne (Or.inr h)
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
          have hdge2 : 2 ≤ d := by omega
          have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdm
          have hdlt : d < m := by omega
          rcases ih d hdlt hdge2 with ⟨q, hqprime, hqdvd⟩
          exact ⟨q, hqprime, Nat.dvd_trans hqdvd hdm⟩
        · exfalso
          exact hd (fun h => False.elim (hdm h))

/-- Euclid's theorem: for every natural number `n` there exists a prime larger
than `n`. -/
theorem infinitude_of_primes : ∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p := by
  intro n
  have hN : 2 ≤ fact n + 1 := by
    have h := fact_pos n
    omega
  rcases exists_prime_dvd (fact n + 1) hN with ⟨p, hpprime, hpdvd⟩
  refine ⟨p, ?_, hpprime⟩
  by_cases hnp : n < p
  · exact hnp
  · exfalso
    have hpn : p ≤ n := Nat.le_of_not_lt hnp
    have hppos : 0 < p := by have h := hpprime.1; omega
    have hpdvdfact : p ∣ fact n := dvd_fact hppos hpn
    have hdvd1 : p ∣ (fact n + 1) - fact n := Nat.dvd_sub hpdvd hpdvdfact
    have hdvdone : p ∣ 1 := by simpa using hdvd1
    have hp1 : p = 1 := Nat.dvd_one.mp hdvdone
    have hp2 : 2 ≤ p := hpprime.1
    omega

/-! ## Executable edge-case checks -/

example : fact 0 = 1 := by decide
example : fact 1 = 1 := by decide
example : fact 2 = 2 := by decide
example : fact 5 = 120 := by decide
example : fact 1 + 1 = 2 := by decide

#check infinitude_of_primes
#print axioms fact_pos
#print axioms dvd_fact
#print axioms exists_prime_dvd
#print axioms infinitude_of_primes

/- Fail compilation if any exported theorem depends on axioms beyond the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).  This
rejects unproven placeholders and locally declared nonstandard axioms. -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``InfinitudeOfPrimes.fact_pos,
     ``InfinitudeOfPrimes.dvd_fact,
     ``InfinitudeOfPrimes.exists_prime_dvd,
     ``InfinitudeOfPrimes.infinitude_of_primes]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"

end InfinitudeOfPrimes
