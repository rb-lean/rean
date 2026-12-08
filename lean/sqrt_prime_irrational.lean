import Init
import Init.Data.Nat.Gcd
import Init.Data.Nat.Coprime
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.Grind

/-!
# Irrationality of the Square Root of a Prime

This file gives a self-contained, kernel-checked proof that if `p` is prime then
there are no positive natural numbers `a` and `b` with `a * a = p * b * b`.  In
other words, the square root of every prime is irrational.

Lean 4's core library provides the gcd and coprimality notions but not a
`Nat.Prime` predicate, so we define the standard one here: a natural number `p`
is prime exactly when `2 ≤ p` and its only positive divisors are `1` and `p`.

The reduced form of the statement includes the coprimality hypothesis
`Nat.Coprime a b`.  Starting from `a * a = p * b * b`, primality and Euclid's
lemma give `p ∣ a`; writing `a = p * c` and cancelling `p` gives `p ∣ b * b`,
and Euclid's lemma again, via `Nat.Coprime.dvd_of_dvd_mul_left`, gives `p ∣ b`.
Thus `p` divides both `a` and `b`, so
`p` divides their gcd `1`, forcing `p = 1`, which contradicts `2 ≤ p`.

The general statement without the coprimality hypothesis follows by strong
induction on `b`: after dividing one factor of `p` out of both `a` and `b`, the
same argument produces a smaller positive value of `b`, contradicting the
induction hypothesis.

The Redblue companion files are `theorems/sqrt_prime_irrational.rb`,
`modules/SqrtPrimeIrrational.rb`, and `tests/sqrt_prime_irrational_test.rb`.
-/

namespace Nat

/-- A natural number `p` is prime when it is at least two and its only positive
divisors are `1` and `p`. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

end Nat

namespace SqrtPrimeIrrational

open Nat

/-- If a prime does not divide `a`, then it is coprime to `a`. -/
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
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left (coprime_of_not_dvd hp hpa) h)

/-- Reduced form: there is no solution with `a` and `b` coprime.  The proof
mirrors the divisibility chain and the coprimality contradiction. -/
theorem sqrt_prime_irrational (p : Nat) (hp : Nat.Prime p) :
    ¬ ∃ a b : Nat, Nat.Coprime a b ∧ 0 < b ∧ a*a = p*b*b := by
  rintro ⟨a, b, hcop, hb, h⟩
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hpaa : p ∣ a*a := by
    exact ⟨b*b, by rw [h, Nat.mul_assoc]⟩
  have hpa : p ∣ a := by
    rcases euclid_lemma hp hpaa with h' | h' <;> exact h'
  rcases hpa with ⟨c, hc⟩
  have hpa' : p ∣ a := ⟨c, hc⟩
  have hpb2 : p ∣ b*b := by
    refine ⟨c*c, ?_⟩
    have h2 : p*(b*b) = p*(p*(c*c)) := by
      calc
        p*(b*b) = p*b*b := by rw [Nat.mul_assoc]
        _ = a*a := h.symm
        _ = (p*c)*(p*c) := by rw [hc]
        _ = p*(p*(c*c)) := by grind
    exact Nat.mul_left_cancel hp0 h2
  have hpb : p ∣ b := by
    rcases euclid_lemma hp hpb2 with h' | h' <;> exact h'
  have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa' hpb
  have hcop' : Nat.gcd a b = 1 := hcop
  have hp_dvd_one : p ∣ 1 := hcop' ▸ hpg
  have hp1 : p = 1 := Nat.dvd_one.mp hp_dvd_one
  omega

/-- Auxiliary strong-induction statement used for the general no-solution
theorem. -/
theorem no_solution_aux (p : Nat) (hp : Nat.Prime p) :
    ∀ b : Nat, 0 < b → ¬ ∃ a : Nat, a*a = p*b*b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb ⟨a, ha⟩
    have hp2 : 2 ≤ p := hp.1
    have hp0 : 0 < p := by omega
    have hpaa : p ∣ a*a := by
      exact ⟨b*b, by rw [ha, Nat.mul_assoc]⟩
    have hpa : p ∣ a := by
      rcases euclid_lemma hp hpaa with h' | h' <;> exact h'
    rcases hpa with ⟨c, hc⟩
    have hpb2 : p ∣ b*b := by
      refine ⟨c*c, ?_⟩
      have h2 : p*(b*b) = p*(p*(c*c)) := by
        calc
          p*(b*b) = p*b*b := by rw [Nat.mul_assoc]
          _ = a*a := ha.symm
          _ = (p*c)*(p*c) := by rw [hc]
          _ = p*(p*(c*c)) := by grind
      exact Nat.mul_left_cancel hp0 h2
    have hpb : p ∣ b := by
      rcases euclid_lemma hp hpb2 with h' | h' <;> exact h'
    rcases hpb with ⟨d, hd⟩
    have hdpos : 0 < d := by
      by_cases hd0 : d = 0
      · rw [hd0, Nat.mul_zero] at hd
        omega
      · omega
    have hdlt : d < b := by
      rw [hd]
      calc
        d = 1*d := by rw [Nat.one_mul]
        _ < p*d := Nat.mul_lt_mul_of_pos_right hp.1 hdpos
    have hc_eq : c*c = p*d*d := by
      have h1 : (p*c)*(p*c) = p*(p*d)*(p*d) := by
        calc
          (p*c)*(p*c) = a*a := by rw [hc]
          _ = p*b*b := ha
          _ = p*(p*d)*(p*d) := by rw [hd]
      have h2 : p*(p*(c*c)) = p*(p*(p*(d*d))) := by
        calc
          p*(p*(c*c)) = (p*c)*(p*c) := by grind
          _ = p*(p*d)*(p*d) := h1
          _ = p*(p*(p*(d*d))) := by grind
      have h3 : p*(c*c) = p*(p*(d*d)) := Nat.mul_left_cancel hp0 h2
      have h4 : c*c = p*(d*d) := Nat.mul_left_cancel hp0 h3
      simpa [Nat.mul_assoc] using h4
    exact ih d hdlt hdpos ⟨c, hc_eq⟩

/-- General form: for every prime `p` there are no positive naturals `a`, `b`
with `a*a = p*b*b`. -/
theorem sqrt_prime_irrational_general (p : Nat) (hp : Nat.Prime p) :
    ¬ ∃ a b : Nat, 0 < b ∧ a*a = p*b*b := by
  rintro ⟨a, b, hb, h⟩
  exact no_solution_aux p hp b hb ⟨a, h⟩

/-- The fully quantified general form. -/
theorem sqrt_prime_irrational_forall :
    ∀ p : Nat, Nat.Prime p → ¬ ∃ a b : Nat, 0 < b ∧ a*a = p*b*b := by
  intro p hp
  exact sqrt_prime_irrational_general p hp

#check sqrt_prime_irrational
#print axioms sqrt_prime_irrational
#check sqrt_prime_irrational_general
#print axioms sqrt_prime_irrational_general
#check sqrt_prime_irrational_forall
#print axioms sqrt_prime_irrational_forall

end SqrtPrimeIrrational
