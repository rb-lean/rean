import Init
import Init.Data.Nat.Gcd
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Lemmas
import Init.Grind
import Lean.Elab.Command

/-!
# Characterization of Primitive Pythagorean Triples

This file gives a self-contained, kernel-checked characterization of primitive
integer right triangles.  For positive natural numbers `a`, `b`, and `c` whose
legs are coprime, the Pythagorean identity

  `a^2 + b^2 = c^2`

holds exactly when the triple has Euclid's parametrization

  `a = m^2 - n^2`, `b = 2 * m * n`, `c = m^2 + n^2`

(or the same formulas with the two legs exchanged), where `n < m`, the
parameters `m` and `n` are coprime, and `m - n` is odd.  The parity condition
is exactly what rules out the degenerate case in which both legs are odd.

Because core Lean 4.36 does not provide `Nat.Even` or `Nat.Odd`, this file
defines local notions of even and odd in the `PythagoreanTriples` namespace,
proves the basic parity lemmas used by the argument, and then establishes the
two directions of the characterization.  The forward direction writes the
legs as `(c - a) / 2` and `(c + a) / 2`, uses coprimality to show that each of
these two numbers is a perfect square, and recovers the Euclid parameters.
The reverse direction is a direct algebraic verification, with the identity
`m^2 - n^2 + n^2 = m^2` supplied to the `grind` normalizer.

The development uses only core Lean tactics (`rcases`, `omega`, `simp`, and
`grind`); it has no dependency on Mathlib.  The final guard checks that every
exported theorem depends only on the three standard Lean axioms.
-/

namespace PythagoreanTriples

def Even (n : Nat) : Prop := ∃ k : Nat, n = 2 * k

def Odd (n : Nat) : Prop := ∃ k : Nat, n = 2 * k + 1

theorem even_or_odd : ∀ n : Nat, Even n ∨ Odd n
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 => by
      rcases even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inr ⟨k, by omega⟩
      · exact Or.inl ⟨k + 1, by omega⟩

theorem not_even_and_odd {n : Nat} : ¬ (Even n ∧ Odd n) := by
  intro h
  rcases h with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  omega

theorem odd_of_not_even {n : Nat} (h : ¬ Even n) : Odd n := by
  rcases even_or_odd n with he | ho
  · exact absurd he h
  · exact ho

theorem even_of_not_odd {n : Nat} (h : ¬ Odd n) : Even n := by
  rcases even_or_odd n with he | ho
  · exact he
  · exact absurd ho h

theorem even_zero : Even 0 := ⟨0, rfl⟩

theorem even_two_mul (k : Nat) : Even (2 * k) := ⟨k, rfl⟩

theorem odd_two_mul_add_one (k : Nat) : Odd (2 * k + 1) := ⟨k, rfl⟩

theorem Even.add {a b : Nat} (ha : Even a) (hb : Even b) : Even (a + b) := by
  rcases ha with ⟨p, rfl⟩
  rcases hb with ⟨q, rfl⟩
  exact ⟨p + q, by grind⟩

theorem Even.mul_left {a b : Nat} (ha : Even a) : Even (a * b) := by
  rcases ha with ⟨p, rfl⟩
  exact ⟨p * b, by rw [Nat.mul_assoc]⟩

theorem Even.mul_right (a : Nat) {b : Nat} (hb : Even b) : Even (a * b) := by
  rcases hb with ⟨q, rfl⟩
  exact ⟨a * q, by rw [Nat.mul_left_comm]⟩

theorem Even.mul {a b : Nat} (ha : Even a) (_hb : Even b) : Even (a * b) :=
  Even.mul_left ha

theorem Odd.mul {a b : Nat} (ha : Odd a) (hb : Odd b) : Odd (a * b) := by
  rcases ha with ⟨p, rfl⟩
  rcases hb with ⟨q, rfl⟩
  exact ⟨2 * (p * q) + p + q, by grind⟩

theorem Odd.add_even {a b : Nat} (ha : Odd a) (hb : Even b) : Odd (a + b) := by
  rcases ha with ⟨p, rfl⟩
  rcases hb with ⟨q, rfl⟩
  exact ⟨p + q, by grind⟩

theorem Even.add_odd {a b : Nat} (ha : Even a) (hb : Odd b) : Odd (a + b) := by
  rcases ha with ⟨p, rfl⟩
  rcases hb with ⟨q, rfl⟩
  exact ⟨p + q, by grind⟩

theorem Odd.add_odd {a b : Nat} (ha : Odd a) (hb : Odd b) : Even (a + b) := by
  rcases ha with ⟨p, rfl⟩
  rcases hb with ⟨q, rfl⟩
  exact ⟨p + q + 1, by grind⟩

theorem Odd.sub_odd {a b : Nat} (hba : b ≤ a) (ha : Odd a) (hb : Odd b) : Even (a - b) := by
  rcases ha with ⟨p, hp⟩
  rcases hb with ⟨q, hq⟩
  have hpq : q ≤ p := by omega
  exact ⟨p - q, by omega⟩

theorem Odd.pow_two {n : Nat} (h : Odd n) : Odd (n ^ 2) := by
  rw [Nat.pow_two]
  exact Odd.mul h h

theorem Even.pow_two {n : Nat} (h : Even n) : Even (n ^ 2) := by
  rw [Nat.pow_two]
  exact Even.mul_left h

/-- If two coprime naturals multiply to a square, each is a square. -/
theorem coprime_mul_eq_sq {u v t : Nat}
    (hu : 0 < u) (hcop : Nat.Coprime u v) (h : u * v = t * t) :
    ∃ r s : Nat, u = r * r ∧ v = s * s := by
  have hGpos : 0 < Nat.gcd u t := Nat.gcd_pos_of_pos_left t hu
  rcases Nat.gcd_dvd_left u t with ⟨u1, hu1⟩
  rcases Nat.gcd_dvd_right u t with ⟨t1, ht1⟩
  have hu1pos : 0 < u1 := by
    rcases Nat.eq_zero_or_pos u1 with hz | hp
    · rw [hz, Nat.mul_zero] at hu1; omega
    · exact hp
  have hcop1 : Nat.Coprime u1 t1 := by
    let d := Nat.gcd u1 t1
    have hdu1 : d ∣ u1 := Nat.gcd_dvd_left u1 t1
    have hdt1 : d ∣ t1 := Nat.gcd_dvd_right u1 t1
    have hGd_u : Nat.gcd u t * d ∣ u := by
      rcases hdu1 with ⟨x, hx⟩
      exact ⟨x, by rw [hu1, hx]; grind⟩
    have hGd_t : Nat.gcd u t * d ∣ t := by
      rcases hdt1 with ⟨y, hy⟩
      exact ⟨y, by rw [ht1, hy]; grind⟩
    have hdg : Nat.gcd u t * d ∣ Nat.gcd u t := Nat.dvd_gcd hGd_u hGd_t
    have hdle : Nat.gcd u t * d ≤ Nat.gcd u t := Nat.le_of_dvd hGpos hdg
    have hdle' : Nat.gcd u t * d ≤ Nat.gcd u t * 1 := by rwa [Nat.mul_one]
    have hdle_d : d ≤ 1 := Nat.le_of_mul_le_mul_left hdle' hGpos
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left t1 hu1pos
    have hd1 : d = 1 := by omega
    rw [Nat.coprime_iff_gcd_eq_one]
    exact hd1
  have heq : u1 * v = Nat.gcd u t * (t1 * t1) := by
    have h' : Nat.gcd u t * (u1 * v) = Nat.gcd u t * (Nat.gcd u t * (t1 * t1)) := by
      calc
        Nat.gcd u t * (u1 * v) = (Nat.gcd u t * u1) * v := by rw [Nat.mul_assoc]
        _ = u * v := by rw [← hu1]
        _ = t * t := h
        _ = (Nat.gcd u t * t1) * (Nat.gcd u t * t1) := by rw [← ht1]
        _ = Nat.gcd u t * (Nat.gcd u t * (t1 * t1)) := by grind
    exact Nat.mul_left_cancel hGpos h'
  have hcop_sq : Nat.Coprime u1 (t1 * t1) := by
    simpa [Nat.pow_two] using hcop1.pow_right 2
  have hu1g : u1 ∣ Nat.gcd u t := by
    exact hcop_sq.dvd_of_dvd_mul_right ⟨v, heq.symm⟩
  rcases hu1g with ⟨w, hG_eq⟩
  have hu_eq : u = u1 * u1 * w := by
    rw [hu1, hG_eq]
    grind
  have hv_eq : v = w * (t1 * t1) := by
    have hc2 : u1 * v = u1 * (w * (t1 * t1)) := by
      rw [heq, hG_eq]
      grind
    exact Nat.mul_left_cancel hu1pos hc2
  have hw_dvd_u : w ∣ u := ⟨u1 * u1, by rw [hu_eq]; grind⟩
  have hw_dvd_v : w ∣ v := ⟨t1 * t1, by rw [hv_eq]⟩
  have hw_dvd_one : w ∣ 1 := by
    have : w ∣ Nat.gcd u v := Nat.dvd_gcd hw_dvd_u hw_dvd_v
    rw [hcop.gcd_eq_one] at this
    exact this
  have hw : w = 1 := Nat.eq_one_of_dvd_one hw_dvd_one
  refine ⟨u1, t1, ?_, ?_⟩
  · rw [hu_eq, hw, Nat.mul_one]
  · rw [hv_eq, hw, Nat.one_mul]


/-- If `a` and `b` are coprime and `a^2 + b^2 = c^2`, then `a` is coprime to `c`. -/
theorem coprime_left_add_sq {a b c : Nat}
    (hcop : Nat.Coprime a b) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    Nat.Coprime a c := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hga : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
  have hgc : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
  have hga2 : Nat.gcd a c ∣ a ^ 2 := by
    simpa [Nat.pow_two] using Nat.dvd_trans hga (Nat.dvd_mul_right a a)
  have hgc2 : Nat.gcd a c ∣ c ^ 2 := by
    simpa [Nat.pow_two] using Nat.dvd_trans hgc (Nat.dvd_mul_right c c)
  have hsub : c ^ 2 - a ^ 2 = b ^ 2 := by
    have hc : c ^ 2 = b ^ 2 + a ^ 2 := by rw [← h, Nat.add_comm]
    exact Nat.sub_eq_of_eq_add hc
  have hgb2 : Nat.gcd a c ∣ b ^ 2 := by
    have hd := Nat.dvd_sub hgc2 hga2
    rwa [hsub] at hd
  have hgcop : Nat.Coprime (Nat.gcd a c) b := hcop.coprime_dvd_left hga
  have hgcop2 : Nat.Coprime (Nat.gcd a c) (b ^ 2) := by
    simpa [Nat.pow_two] using hgcop.pow_right 2
  exact Nat.Coprime.eq_one_of_dvd hgcop2 hgb2

/-- If `a` and `b` are coprime and `a^2 + b^2 = c^2`, then `b` is coprime to `c`. -/
theorem coprime_right_add_sq {a b c : Nat}
    (hcop : Nat.Coprime a b) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    Nat.Coprime b c := by
  have h' : b ^ 2 + a ^ 2 = c ^ 2 := by rw [Nat.add_comm, h]
  exact coprime_left_add_sq (a := b) (b := a) (c := c) hcop.symm h'

/-- Coprime naturals cannot both be even. -/
theorem not_both_even {a b : Nat} (hcop : Nat.Coprime a b) :
    ¬ (Even a ∧ Even b) := by
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  have h2a : 2 ∣ a := ⟨p, by omega⟩
  have h2b : 2 ∣ b := ⟨q, by omega⟩
  have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
  rw [hcop.gcd_eq_one] at h2g
  have h21 : 2 = 1 := Nat.eq_one_of_dvd_one h2g
  omega

/-- The two legs of a Pythagorean triple cannot both be odd. -/
theorem not_both_odd {a b c : Nat} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ¬ (Odd a ∧ Odd b) := by
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  let S := p * p + p + q * q + q
  have hc2e : Even (c ^ 2) := by
    refine ⟨2 * S + 1, ?_⟩
    rw [← h, hp, hq]
    dsimp [S]
    grind
  have hce : Even c := by
    rcases even_or_odd c with hce | hco
    · exact hce
    · have hco2 : Odd (c ^ 2) := Odd.pow_two hco
      exact absurd ⟨hc2e, hco2⟩ not_even_and_odd
  rcases hce with ⟨k, hk⟩
  have hc2 : c ^ 2 = 4 * (k * k) := by
    rw [hk]
    grind
  have hab2 : a ^ 2 + b ^ 2 = 4 * S + 2 := by
    rw [hp, hq]
    dsimp [S]
    grind
  have heq : 4 * (k * k) = 4 * S + 2 := by
    calc
      4 * (k * k) = c ^ 2 := hc2.symm
      _ = a ^ 2 + b ^ 2 := h.symm
      _ = 4 * S + 2 := hab2
  have hdiff : 4 * (k * k) - 4 * S = 2 := by
    apply Nat.sub_eq_of_eq_add
    rw [heq, Nat.add_comm]
  have h42 : 4 ∣ 2 := by
    have h4a : 4 ∣ 4 * (k * k) := ⟨k * k, rfl⟩
    have h4b : 4 ∣ 4 * S := ⟨S, rfl⟩
    have hd := Nat.dvd_sub h4a h4b
    rwa [hdiff] at hd
  have hle : 4 ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) h42
  omega

/-- If `a` is odd and `b` is even in a Pythagorean triple, then `c` is odd. -/
theorem odd_c_of_add_sq {a b c : Nat}
    (h : a ^ 2 + b ^ 2 = c ^ 2) (ha : Odd a) (hb : Even b) :
    Odd c := by
  have hc2o : Odd (c ^ 2) := by
    have hsum : Odd (a ^ 2 + b ^ 2) := Odd.add_even (Odd.pow_two ha) (Even.pow_two hb)
    rwa [h] at hsum
  rcases even_or_odd c with hce | hco
  · exfalso
    exact not_even_and_odd ⟨Even.pow_two hce, hc2o⟩
  · exact hco

/-- Forward direction when the second leg `b` is even: construct the Euclid
parameters `m` and `n`. -/
theorem forward_of_right_even {a b c : Nat}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hb_even : Even b) (ha_odd : Odd a) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ∃ m n : Nat, n < m ∧ Nat.Coprime m n ∧ Odd (m - n) ∧
      a = m ^ 2 - n ^ 2 ∧ b = 2 * m * n ∧ c = m ^ 2 + n ^ 2 := by
  have hac : Nat.Coprime a c := coprime_left_add_sq hcop h
  have hc_odd : Odd c := odd_c_of_add_sq h ha_odd hb_even
  have hb2pos : 0 < b ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos hb hb
  have hac2_lt : a ^ 2 < c ^ 2 := by
    have : c ^ 2 = a ^ 2 + b ^ 2 := h.symm
    omega
  have hac_lt : a < c :=
    (Nat.pow_lt_pow_iff_left (by decide : (2 : Nat) ≠ 0)).mp hac2_lt
  have hale : a ≤ c := Nat.le_of_lt hac_lt
  rcases Odd.sub_odd hale hc_odd ha_odd with ⟨u, hu⟩
  rcases Odd.add_odd hc_odd ha_odd with ⟨v, hv⟩
  have hcuv : c = u + v := by
    have h2 : 2 * c = 2 * (u + v) := by omega
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  have hv_eq : v = u + a := by omega
  have ha_eq : a = v - u := by
    have hvu : v - u = a := by
      apply Nat.sub_eq_of_eq_add
      rw [hv_eq, Nat.add_comm]
    exact hvu.symm
  have huv_lt : u < v := by omega
  have hb2fac : b ^ 2 = (c + a) * (c - a) := by
    have hca : c ^ 2 = b ^ 2 + a ^ 2 := by rw [← h, Nat.add_comm]
    have hb2a : c ^ 2 - a ^ 2 = b ^ 2 := Nat.sub_eq_of_eq_add hca
    have hfac : c ^ 2 - a ^ 2 = (c + a) * (c - a) := by
      simpa [Nat.pow_two] using Nat.mul_self_sub_mul_self_eq c a
    rw [← hb2a, hfac]
  have hb2uv : b ^ 2 = 4 * (u * v) := by
    rw [hb2fac, hv, hu]
    grind
  rcases hb_even with ⟨t, ht⟩
  have hb2t : b ^ 2 = 4 * (t * t) := by
    rw [ht]
    grind
  have ht2uv : t * t = u * v := by
    have h4 : 4 * (t * t) = 4 * (u * v) := by rw [← hb2t, hb2uv]
    exact Nat.mul_left_cancel (by decide : 0 < 4) h4
  have hca_pos : 0 < c - a := by omega
  have hu_pos : 0 < u := by omega
  have huv_coprime : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := Nat.gcd u v
    have hgu : g ∣ u := Nat.gcd_dvd_left u v
    have hgv : g ∣ v := Nat.gcd_dvd_right u v
    have h2gu : 2 * g ∣ c - a := by
      rw [hu]
      exact Nat.mul_dvd_mul_left 2 hgu
    have h2gv : 2 * g ∣ c + a := by
      rw [hv]
      exact Nat.mul_dvd_mul_left 2 hgv
    have h2g_add : 2 * g ∣ 2 * c := by
      have hd := Nat.dvd_add h2gv h2gu
      rwa [show c + a + (c - a) = 2 * c by omega] at hd
    have h2g_sub : 2 * g ∣ 2 * a := by
      have hd := Nat.dvd_sub h2gv h2gu
      rwa [show c + a - (c - a) = 2 * a by omega] at hd
    have h2g2 : 2 * g ∣ 2 := by
      have hd := Nat.dvd_gcd h2g_sub h2g_add
      rwa [Nat.gcd_mul_left, hac.gcd_eq_one, Nat.mul_one] at hd
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left v hu_pos
    have hle2 : 2 * g ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) h2g2
    have hg1 : g = 1 := by omega
    exact hg1
  rcases coprime_mul_eq_sq hu_pos huv_coprime ht2uv.symm with ⟨n, m, hun, hvm⟩
  have hnm_sq : n * n < m * m := by rw [← hun, ← hvm]; exact huv_lt
  have hnm : n < m :=
    (Nat.pow_lt_pow_iff_left (by decide : (2 : Nat) ≠ 0)).mp (by simpa [Nat.pow_two] using hnm_sq)
  have hmnsq_cop : Nat.Coprime (n * n) (m * m) := by
    rw [← hun, ← hvm]
    exact huv_coprime
  have hmn_cop : Nat.Coprime m n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := Nat.gcd m n
    have hdm : d ∣ m := Nat.gcd_dvd_left m n
    have hdn : d ∣ n := Nat.gcd_dvd_right m n
    have hddm : d * d ∣ m * m := Nat.mul_dvd_mul hdm hdm
    have hddn : d * d ∣ n * n := Nat.mul_dvd_mul hdn hdn
    have hdd_gcd : d * d ∣ Nat.gcd (n * n) (m * m) := Nat.dvd_gcd hddn hddm
    rw [hmnsq_cop.gcd_eq_one] at hdd_gcd
    have hdd1 : d * d = 1 := Nat.eq_one_of_dvd_one hdd_gcd
    have hdd11 : d * d = 1 * 1 := by rw [hdd1]
    exact Nat.mul_self_inj.mp hdd11
  have ha_fac : a = (m + n) * (m - n) := by
    have hamn : a = m * m - n * n := by rw [ha_eq, hun, hvm]
    rw [hamn, Nat.mul_self_sub_mul_self_eq]
  have hmn_odd : Odd (m - n) := by
    apply odd_of_not_even
    intro hmn_even
    have ha_even : Even a := by
      rw [ha_fac]
      exact Even.mul_right (m + n) hmn_even
    exact not_even_and_odd ⟨ha_even, ha_odd⟩
  have htmn : t = m * n := by
    apply Nat.mul_self_inj.mp
    rw [ht2uv, hun, hvm]
    grind
  refine ⟨m, n, hnm, hmn_cop, hmn_odd, ?_, ?_, ?_⟩
  · rw [ha_eq, hun, hvm]
    simp [Nat.pow_two]
  · rw [ht, htmn]
    simp [Nat.mul_assoc]
  · rw [hcuv, hun, hvm]
    simp [Nat.pow_two, Nat.add_comm]

/-- Reverse direction: any Euclid parametrization with `n < m` satisfies the
Pythagorean identity. -/
theorem backward {a b c m n : Nat}
    (hnm : n < m) (_hcop : Nat.Coprime m n) (_hodd : Odd (m - n))
    (hparam : (a = m ^ 2 - n ^ 2 ∧ b = 2 * m * n) ∨
              (a = 2 * m * n ∧ b = m ^ 2 - n ^ 2))
    (hc : c = m ^ 2 + n ^ 2) : a ^ 2 + b ^ 2 = c ^ 2 := by
  have hnmle : n ≤ m := Nat.le_of_lt hnm
  have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnmle 2
  have hsub : m ^ 2 - n ^ 2 + n ^ 2 = m ^ 2 := Nat.sub_add_cancel hsq
  rcases hparam with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb, hc]
    grind
  · rw [ha, hb, hc]
    grind

/-- Characterization of primitive Pythagorean triples.

For positive naturals `a`, `b`, `c` whose legs are coprime, the Pythagorean
identity holds exactly when the triple has Euclid's parametrization by coprime
`m > n` with `m - n` odd, allowing the two legs to be swapped. -/
theorem pythagorean_triples (a b c : Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Nat.Coprime a b) :
    a ^ 2 + b ^ 2 = c ^ 2 ↔
      ∃ m n : Nat, n < m ∧ Nat.Coprime m n ∧ Odd (m - n) ∧
        ((a = m ^ 2 - n ^ 2 ∧ b = 2 * m * n) ∨
         (a = 2 * m * n ∧ b = m ^ 2 - n ^ 2)) ∧
        c = m ^ 2 + n ^ 2 := by
  have _ : 0 < c := hc
  constructor
  · intro h
    have hne := not_both_even hcop
    have hno := not_both_odd h
    rcases even_or_odd a with hae | hao
    · rcases even_or_odd b with hbe | hbo
      · exact absurd ⟨hae, hbe⟩ hne
      · have h' : b ^ 2 + a ^ 2 = c ^ 2 := by rw [Nat.add_comm, h]
        rcases forward_of_right_even (a := b) (b := a) (c := c)
            hb ha hcop.symm hae hbo h' with
          ⟨m, n, hnm, hcopmn, hodd, hb_eq, ha_eq, hc_eq⟩
        exact ⟨m, n, hnm, hcopmn, hodd, Or.inr ⟨ha_eq, hb_eq⟩, hc_eq⟩
    · rcases even_or_odd b with hbe | hbo
      · rcases forward_of_right_even ha hb hcop hbe hao h with
          ⟨m, n, hnm, hcopmn, hodd, ha_eq, hb_eq, hc_eq⟩
        exact ⟨m, n, hnm, hcopmn, hodd, Or.inl ⟨ha_eq, hb_eq⟩, hc_eq⟩
      · exact absurd ⟨hao, hbo⟩ hno
  · rintro ⟨m, n, hnm, hcopmn, hodd, hparam, hc⟩
    exact backward hnm hcopmn hodd hparam hc

/- Concrete arithmetic sanity checks for the parametrization. -/
example : (3 : Nat) ^ 2 + 4 ^ 2 = 5 ^ 2 := by decide
example : (5 : Nat) ^ 2 + 12 ^ 2 = 13 ^ 2 := by decide
example : (8 : Nat) ^ 2 + 15 ^ 2 = 17 ^ 2 := by decide

#print axioms even_or_odd
#print axioms coprime_mul_eq_sq
#print axioms not_both_even
#print axioms not_both_odd
#print axioms odd_c_of_add_sq
#print axioms forward_of_right_even
#print axioms backward
#print axioms pythagorean_triples

/- Fail compilation if any exported theorem depends on axioms beyond the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).  This
rejects locally declared nonstandard axioms as well as unproven placeholder
axioms. -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``PythagoreanTriples.even_or_odd,
     ``PythagoreanTriples.coprime_mul_eq_sq,
     ``PythagoreanTriples.not_both_even,
     ``PythagoreanTriples.not_both_odd,
     ``PythagoreanTriples.odd_c_of_add_sq,
     ``PythagoreanTriples.forward_of_right_even,
     ``PythagoreanTriples.backward,
     ``PythagoreanTriples.pythagorean_triples]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"

end PythagoreanTriples
