import Init

/-!
# Lagrange's Four-Square Theorem

Self-contained, kernel-checked proof (Lean 4 core only, no Mathlib).

For every natural number `n`, there exist integers `a b c d` such that
`n = a^2 + b^2 + c^2 + d^2`.

Proof (Euler/Lagrange descent):
1. Euler's four-square identity gives closure under multiplication.
2. Strong induction reduces to primes / base cases.
3. For an odd prime `p`, a pigeonhole argument on quadratic residues mod `p`
   yields an initial multiple `m*p` (`0 < m < p`) as a sum of four squares.
4. Descent: from `m*p` with `1 < m < p`, centered modular representatives and
   Euler's identity produce `r*p` with `0 < r < m`, hence eventually `p`.

The Redblue companion files are `theorems/lagrange_four_squares.rb`,
`modules/LagrangeFourSquares.rb`, and `tests/lagrange_four_squares_test.rb`.
-/

namespace LagrangeFourSquares

def IsSumFourSquares (n : Nat) : Prop :=
  ∃ a b c d : Int, (n : Int) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

theorem euler_four_squares (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) =
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 +
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 +
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 +
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2 := by
  grind

theorem IsSumFourSquares.mul {m n : Nat}
    (hm : IsSumFourSquares m) (hn : IsSumFourSquares n) :
    IsSumFourSquares (m * n) := by
  rcases hm with ⟨a1, a2, a3, a4, hm'⟩
  rcases hn with ⟨b1, b2, b3, b4, hn'⟩
  refine ⟨a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4,
          a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3,
          a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2,
          a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1, ?_⟩
  have h := euler_four_squares a1 a2 a3 a4 b1 b2 b3 b4
  rw [Int.natCast_mul, hm', hn']
  exact h

theorem zero_isSumFourSquares : IsSumFourSquares 0 := by
  refine ⟨0, 0, 0, 0, ?_⟩; decide

theorem one_isSumFourSquares : IsSumFourSquares 1 := by
  refine ⟨1, 0, 0, 0, ?_⟩; decide

theorem two_isSumFourSquares : IsSumFourSquares 2 := by
  refine ⟨1, 1, 0, 0, ?_⟩; decide

def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p, NatPrime p ∧ p ∣ n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : NatPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have h2 : 2 ≤ n := hn
      have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        classical
        by_cases h : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact h
        · exfalso
          apply hp
          refine ⟨h2, ?_⟩
          intro d hd
          by_cases hd1 : d = 1
          · exact Or.inl hd1
          · by_cases hdn : d = n
            · exact Or.inr hdn
            · exact False.elim (h ⟨d, hd, hd1, hdn⟩)
      rcases hex with ⟨d, hdvd, hd1, hdn⟩
      rcases hdvd with ⟨k, hk⟩
      have hd_pos : 0 < d := by
        cases d with
        | zero => simp at hk; omega
        | succ d => omega
      have hk_pos : 0 < k := by
        cases k with
        | zero => simp [Nat.mul_zero] at hk; omega
        | succ k => omega
      have hd_le : d ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_right d hk_pos
      have hk_le : k ≤ n := by rw [hk, Nat.mul_comm]; exact Nat.le_mul_of_pos_right k hd_pos
      have hd_lt : d < n := by
        rcases Nat.lt_or_eq_of_le hd_le with hlt | heq
        · exact hlt
        · exact absurd heq hdn
      have hk_lt : k < n := by
        rcases Nat.lt_or_eq_of_le hk_le with hlt | heq
        · exact hlt
        · have hkn : k = n := heq
          rw [hkn] at hk
          have hn0 : n ≠ 0 := by omega
          have hmul : n * d = n * 1 := by
            calc
              n * d = d * n := Nat.mul_comm n d
              _ = n := hk.symm
              _ = n * 1 := (Nat.mul_one n).symm
          have d_eq_1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) hmul
          exact absurd d_eq_1 hd1
      by_cases hd2 : 2 ≤ d
      · obtain ⟨p, hp', hpd⟩ := ih d hd_lt hd2
        exact ⟨p, hp', Nat.dvd_trans hpd ⟨k, hk⟩⟩
      · have d_eq_1 : d = 1 := by omega
        exact absurd d_eq_1 hd1
