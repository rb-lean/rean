import Init
import Init.Data.Nat.Gcd
import Init.Data.Nat.Coprime

/-!
# Euclid's Lemma

This file contains a self-contained, kernel-checked proof of Euclid's lemma for
natural numbers: if a prime `p` divides a product `a * b`, then `p` divides `a`
or `p` divides `b`.

Lean 4's core library provides the gcd and coprimality notions but not a
`Nat.Prime` predicate, so we define the standard one here: a natural number `p`
is prime exactly when `2 ≤ p` and its only positive divisors are `1` and `p`.

The proof follows the classical coprimality argument.  If `p` does not divide
`a`, then `gcd p a` is a divisor of the prime `p` that is not equal to `p`, so
it must be `1`; hence `p` and `a` are coprime.  The divisor-product lemma
`Nat.Coprime.dvd_of_dvd_mul_left` then removes the `a` factor from `p ∣ a * b`
and concludes `p ∣ b`.

The Redblue companion files are `theorems/euclid_lemma.rb`,
`modules/EuclidLemma.rb`, and `tests/euclid_lemma_test.rb`.
-/

namespace Nat

/-- A natural number `p` is prime when it is at least two and its only positive
divisors are `1` and `p`. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

end Nat

namespace EuclidLemma

open Nat

/-- If a prime does not divide `a`, then it is coprime to `a`.

This is the coprimality half of the proof: `gcd p a` divides the prime `p`, so
it is either `1` or `p`; the latter would force `p ∣ a`. -/
theorem coprime_of_not_dvd {p a : Nat} (hp : Nat.Prime p) (hpa : ¬ p ∣ a) :
    Nat.Coprime p a := by
  have hgdp : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgdp with hg1 | hgp
  · exact hg1
  · exfalso
    apply hpa
    have hgda : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rwa [hgp] at hgda

/-- Euclid's lemma: a prime dividing a product divides one of the factors. -/
theorem euclid_lemma {p a b : Nat} (hp : Nat.Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · exact Or.inr ((coprime_of_not_dvd hp hpa).dvd_of_dvd_mul_left h)

/-- The quantified form of Euclid's lemma, stated with explicit binders as
`∀ {p a b}, Nat.Prime p → p ∣ a*b → p ∣ a ∨ p ∣ b`. -/
theorem euclid_lemma_forall : ∀ {p a b : Nat}, Nat.Prime p → p ∣ a*b → p ∣ a ∨ p ∣ b := by
  intro p a b hp h
  exact euclid_lemma hp h

#check euclid_lemma
#print axioms euclid_lemma

end EuclidLemma
