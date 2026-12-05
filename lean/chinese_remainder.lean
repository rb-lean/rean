import Init.Data.Nat.Gcd
import Init.Data.Int.Gcd
import Init.Data.Int.DivMod.Lemmas
import Init.Omega
import Init.Grind

/-!
# The Chinese Remainder Theorem

This file contains a self-contained, kernel-checked proof of the Chinese
Remainder Theorem for natural numbers.  It uses only Lean 4's core library:
Bézout's identity is proved from the Euclidean algorithm, and the resulting
integer solution is reduced to a natural number modulo `n * m`.

For coprime moduli `n` and `m`, every pair of residues `a` and `b` has a
simultaneous solution:

`∃ x : Nat, x % n = a % n ∧ x % m = b % m`.

The Redblue companion files are `theorems/chinese_remainder.rb`,
`modules/ChineseRemainder.rb`, and `tests/chinese_remainder_test.rb`.
-/

namespace ChineseRemainder

/-- Cast a comparison of integer remainders back to a comparison of natural
number remainders.  Both integers are assumed nonnegative so that `toNat`
commutes with the cast. -/
theorem nat_mod_eq_of_int_emod_eq {n : Nat} {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x % (n : Int) = y % (n : Int)) : x.toNat % n = y.toNat % n := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  exact h

/-- Bézout's identity for coprime natural numbers, with integer coefficients.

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

/-- The Chinese Remainder Theorem for natural numbers.

If `n` and `m` are coprime, then for arbitrary residues `a` and `b` there is a
natural number `x` congruent to `a` modulo `n` and to `b` modulo `m`. -/
theorem chinese_remainder {m n a b : Nat} (h : Nat.Coprime n m) :
    ∃ x : Nat, x % n = a % n ∧ x % m = b % m := by
  have hg : Nat.gcd n m = 1 := h
  by_cases hn : n = 0
  · subst n
    have hm : m = 1 := by simpa using hg
    subst m
    exact ⟨a, by simp [Nat.mod_one]⟩
  · by_cases hm : m = 0
    · subst m
      have hn1 : n = 1 := by simpa using hg
      subst n
      exact ⟨b, by simp [Nat.mod_one]⟩
    · obtain ⟨u, v, huv⟩ := bezout n m hg
      let K : Int := ((b : Int) - (a : Int)) * u
      let X : Int := (a : Int) + (n : Int) * K
      let N : Nat := n * m
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hNpos : 0 < N := Nat.mul_pos hnpos hmpos
      have hNne : (N : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hNpos)
      have hx0 : 0 ≤ X % (N : Int) := Int.emod_nonneg X hNne
      let x : Nat := (X % (N : Int)).toNat
      refine ⟨x, ?_, ?_⟩
      · have hdvdn : (n : Int) ∣ (N : Int) := by
          refine ⟨(m : Int), ?_⟩
          simp [N, Int.natCast_mul]
        have h1 : (X % (N : Int)) % (n : Int) = X % (n : Int) :=
          Int.emod_emod_of_dvd (n := X) hdvdn
        have h2 : X % (n : Int) = (a : Int) % (n : Int) := by
          simp only [X, K]
          rw [Int.add_mul_emod_self_left]
        have hmain : (X % (N : Int)) % (n : Int) = (a : Int) % (n : Int) := by
          rw [h1, h2]
        have hcast : ((x : Nat) : Int) = X % (N : Int) := by
          exact Int.toNat_of_nonneg hx0
        have hxint : ((x : Nat) : Int) % (n : Int) = (a : Int) % (n : Int) := by
          rw [hcast, hmain]
        apply nat_mod_eq_of_int_emod_eq (x := (x : Int)) (y := (a : Int))
        · exact Int.natCast_nonneg x
        · exact Int.natCast_nonneg a
        · exact hxint
      · have hXsub : X - (b : Int) = (m : Int) * (((a : Int) - (b : Int)) * v) := by
          simp only [X, K]
          grind
        have hdvdm : (m : Int) ∣ X - (b : Int) := ⟨_, hXsub⟩
        have h2 : X % (m : Int) = (b : Int) % (m : Int) := by
          have hz : (X - (b : Int)) % (m : Int) = 0 := Int.emod_eq_zero_of_dvd hdvdm
          exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 hz
        have hdvdmN : (m : Int) ∣ (N : Int) := by
          refine ⟨(n : Int), ?_⟩
          simp [N, Int.natCast_mul, Int.mul_comm]
        have h1 : (X % (N : Int)) % (m : Int) = X % (m : Int) :=
          Int.emod_emod_of_dvd (n := X) hdvdmN
        have hmain : (X % (N : Int)) % (m : Int) = (b : Int) % (m : Int) := by
          rw [h1, h2]
        have hcast : ((x : Nat) : Int) = X % (N : Int) := by
          exact Int.toNat_of_nonneg hx0
        have hxint : ((x : Nat) : Int) % (m : Int) = (b : Int) % (m : Int) := by
          rw [hcast, hmain]
        apply nat_mod_eq_of_int_emod_eq (x := (x : Int)) (y := (b : Int))
        · exact Int.natCast_nonneg x
        · exact Int.natCast_nonneg b
        · exact hxint

end ChineseRemainder
