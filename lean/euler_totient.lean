import Init
import Init.Omega

/-!
# Euler's Totient Divisor-Sum Identity

This file gives a self-contained, kernel-checked proof that for every positive
natural number `n`,

  `sum over d ∣ n of Nat.totient d = n`.

The development uses only Lean 4's core library, so it can be checked with a
plain `lean lean/euler_totient.lean` invocation (no Mathlib).  Finiteness is
represented by lists: `Nat.divisors n` is the list of positive divisors of `n`
and `Nat.divisorSum` is the sum of a function over that list.

The proof follows the classical bijection between the reduced pairs `(d, a)`
with `d ∣ n`, `a < d`, and `Nat.Coprime (a + 1) d`, and the residues
`k ∈ {0, …, n - 1}`.  For a residue `k` one sets `g = gcd (k + 1) n` and maps
to `(n / g, (k + 1) / g - 1)`; the inverse is
`(d, a) ↦ (a + 1) * (n / d) - 1`.  The fibers over divisors are exactly the
totient blocks, so the total count is both `sum over d ∣ n of Nat.totient d`
and `n`.  This is the Mathlib-free counterpart of the usual `Finset.sum_bij`
argument; `Nat.gcd_div_gcd_div_gcd_of_pos_left` supplies the coprime reduction
that `Nat.card_coprime` provides in the Mathlib development.

The Redblue companion files are `theorems/euler_totient.rb`,
`modules/EulerTotient.rb`, and `tests/euler_totient_test.rb`.
-/

namespace Nat

/-- Euler's totient function: the number of `a` with `1 ≤ a ≤ n` and
`Nat.Coprime a n`.  We represent the interval by `a + 1` for `a` in `range n`. -/
def totient (n : Nat) : Nat :=
  ((List.range n).filter (fun a => decide (Nat.Coprime (a + 1) n))).length

/-- The list of positive divisors of `n`. -/
def divisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (d ∣ n))

/-- Sum a function over the positive divisors of `n`. -/
def divisorSum (f : Nat → Nat) (n : Nat) : Nat :=
  ((divisors n).map f).sum

end Nat

namespace EulerTotient

open Nat

/-- The block of pairs `(d, a)` with `a < d` and `Coprime (a + 1) d`. -/
def fiber (d : Nat) : List (Nat × Nat) :=
  ((List.range d).filter (fun a => decide (Nat.Coprime (a + 1) d))).map
    (fun a => (d, a))

/-- All pairs `(d, a)` with `d ∣ n`, `a < d`, and `Coprime (a + 1) d`. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (Nat.divisors n).flatMap fiber

/-- The pair associated to a residue `k`: write `g = gcd (k+1) n` and reduce
`(k+1) / g` over the denominator `n / g`. -/
def pairOf (n k : Nat) : Nat × Nat :=
  (n / Nat.gcd (k + 1) n, (k + 1) / Nat.gcd (k + 1) n - 1)

/-- The inverse reconstruction of a residue from a reduced pair. -/
def indexOf (n : Nat) (p : Nat × Nat) : Nat :=
  (p.2 + 1) * (n / p.1) - 1

theorem mem_divisors {n d : Nat} (hn : 0 < n) :
    d ∈ Nat.divisors n ↔ d ∣ n := by
  unfold Nat.divisors
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_iff.mpr (Nat.le_of_dvd hn h), h⟩

theorem pairOf_mem {n k : Nat} (hk : k ∈ List.range n) : pairOf n k ∈ pairs n := by
  have hklt : k < n := List.mem_range.mp hk
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hklt
  unfold pairOf pairs
  generalize hm : k + 1 = m
  let g := Nat.gcd m n
  have hmpos : 0 < m := by omega
  have hgle : g ≤ m := Nat.gcd_le_left n hmpos
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n hmpos
  have hgdn : g ∣ n := Nat.gcd_dvd_right m n
  have hgdm : g ∣ m := Nat.gcd_dvd_left m n
  have hdvd : n / g ∣ n := Nat.div_dvd_of_dvd hgdn
  have hdmem : n / g ∈ Nat.divisors n := (mem_divisors hn).mpr hdvd
  have hmn : m ≤ n := by omega
  have hmgle : m / g ≤ n / g := Nat.div_le_div_right hmn
  have hmgpos : 0 < m / g := Nat.div_pos hgle hgpos
  have hag : m / g - 1 < n / g := by omega
  have hcop : Nat.Coprime (m / g - 1 + 1) (n / g) := by
    have hcop' : Nat.Coprime (m / g) (n / g) := by
      have htmp := Nat.gcd_div_gcd_div_gcd_of_pos_left (n := n) (m := m) hn
      rw [Nat.gcd_comm n m] at htmp
      exact (Nat.gcd_comm (m / g) (n / g)).trans htmp
    have hsub : m / g - 1 + 1 = m / g := by omega
    simpa [hsub] using hcop'
  refine List.mem_flatMap.mpr ⟨n / g, hdmem, ?_⟩
  exact List.mem_map.mpr
    ⟨m / g - 1, List.mem_filter.mpr
      ⟨List.mem_range.mpr hag, decide_eq_true hcop⟩, rfl⟩

theorem indexOf_pairOf {n k : Nat} (hk : k ∈ List.range n) :
    indexOf n (pairOf n k) = k := by
  have hklt : k < n := List.mem_range.mp hk
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hklt
  unfold indexOf pairOf
  generalize hm : k + 1 = m
  let g := Nat.gcd m n
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  have hgle : g ≤ m := Nat.gcd_le_left n (by omega)
  have hgdn : g ∣ n := Nat.gcd_dvd_right m n
  have hgdm : g ∣ m := Nat.gcd_dvd_left m n
  have hmgpos : 0 < m / g := Nat.div_pos hgle hgpos
  have hdivm : m / g * g = m := Nat.div_mul_cancel hgdm
  have hdivn : n / (n / g) = g := by
    apply Nat.div_eq_of_eq_mul_left
    · exact Nat.div_pos (Nat.le_of_dvd hn hgdn) hgpos
    · exact (Nat.mul_div_cancel' hgdn).symm
  have hsub : m / g - 1 + 1 = m / g := by omega
  rw [hsub, hdivn, hdivm]
  omega

theorem pairOf_indexOf {n d a : Nat} (hn : 0 < n) (hp : (d, a) ∈ pairs n) :
    pairOf n (indexOf n (d, a)) = (d, a) := by
  unfold pairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨e, hediv, hefiber⟩ := hp
  unfold fiber at hefiber
  rw [List.mem_map] at hefiber
  obtain ⟨b, hbfilter, hbeq⟩ := hefiber
  injection hbeq with hed hba
  subst e
  subst b
  have hdvd : d ∣ n := (mem_divisors hn).mp hediv
  have hfilter := List.mem_filter.mp hbfilter
  have hlt : a < d := List.mem_range.mp hfilter.1
  have hcop : Nat.Coprime (a + 1) d := of_decide_eq_true hfilter.2
  have hdpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) hlt
  have hdle : d ≤ n := Nat.le_of_dvd hn hdvd
  have hgpos : 0 < n / d := Nat.div_pos hdle hdpos
  have hdg : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have ha1le : a + 1 ≤ d := Nat.succ_le_of_lt hlt
  have hprodle : (a + 1) * (n / d) ≤ n := by
    have h := Nat.mul_le_mul_right (n / d) ha1le
    simpa [hdg] using h
  have hkpos : 0 < (a + 1) * (n / d) :=
    Nat.mul_pos (Nat.succ_pos a) hgpos
  have hklt : (a + 1) * (n / d) - 1 < n := by omega
  have hkadd : (a + 1) * (n / d) - 1 + 1 = (a + 1) * (n / d) := by omega
  have hgk : Nat.gcd ((a + 1) * (n / d) - 1 + 1) n = n / d := by
    rw [hkadd]
    calc
      Nat.gcd ((a + 1) * (n / d)) n
          = Nat.gcd ((a + 1) * (n / d)) (d * (n / d)) :=
              congrArg (fun x => Nat.gcd ((a + 1) * (n / d)) x) hdg.symm
      _ = Nat.gcd (a + 1) d * (n / d) := Nat.gcd_mul_right (a + 1) (n / d) d
      _ = 1 * (n / d) := by rw [show Nat.gcd (a + 1) d = 1 from hcop]
      _ = n / d := Nat.one_mul _
  change (n / Nat.gcd ((a + 1) * (n / d) - 1 + 1) n,
    ((a + 1) * (n / d) - 1 + 1) / Nat.gcd ((a + 1) * (n / d) - 1 + 1) n - 1) = (d, a)
  rw [hgk]
  apply Prod.ext
  · exact Nat.div_eq_of_eq_mul_left hgpos hdg.symm
  · change ((a + 1) * (n / d) - 1 + 1) / (n / d) - 1 = a
    rw [hkadd, Nat.mul_div_cancel (a + 1) hgpos]
    omega

theorem pairs_length (n : Nat) :
    (pairs n).length = Nat.divisorSum Nat.totient n := by
  unfold pairs
  rw [List.length_flatMap]
  unfold Nat.divisorSum
  congr 1
  apply List.map_congr_left
  intro d _
  unfold fiber Nat.totient
  simp only [List.length_map]


theorem fiber_nodup (d : Nat) : (fiber d).Nodup := by
  unfold fiber
  rw [List.nodup_iff_pairwise_ne]
  refine List.Pairwise.map (f := fun a => (d, a)) (R := (· ≠ ·)) ?_ ?_
  · intro a b hab hpair
    exact hab (congrArg Prod.snd hpair)
  · exact List.nodup_iff_pairwise_ne.mp
      (List.filter_sublist.nodup (List.nodup_range))

theorem fiber_disjoint {d e : Nat} (hde : d ≠ e) :
    ∀ p ∈ fiber d, ∀ q ∈ fiber e, p ≠ q := by
  intro p hp q hq hpq
  unfold fiber at hp hq
  obtain ⟨a, _, hpa⟩ := List.mem_map.mp hp
  obtain ⟨b, _, hqb⟩ := List.mem_map.mp hq
  rw [← hpa, ← hqb] at hpq
  exact hde (congrArg Prod.fst hpq)

theorem divisors_nodup (n : Nat) : (Nat.divisors n).Nodup := by
  unfold Nat.divisors
  exact List.filter_sublist.nodup (List.nodup_range)

theorem pairs_nodup (n : Nat) : (pairs n).Nodup := by
  unfold pairs
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro d _
    exact List.nodup_iff_pairwise_ne.mp (fiber_nodup d)
  · refine List.Pairwise.imp_of_mem (l := Nat.divisors n) ?_
      (List.nodup_iff_pairwise_ne.mp (divisors_nodup n))
    intro d e _ _ hde
    exact fiber_disjoint hde

theorem map_nodup_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: t, hl, hinj => by
      rw [List.nodup_cons] at hl
      rw [List.map, List.nodup_cons]
      constructor
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨b, hb, hfb⟩ := hmem
        have hba : b = a :=
          hinj b (List.mem_cons_of_mem a hb) a (by simp) hfb
        exact hl.1 (hba ▸ hb)
      · exact map_nodup_of_inj hl.2
          (fun b hb c hc => hinj b (List.mem_cons_of_mem a hb)
            c (List.mem_cons_of_mem a hc))

theorem indexOf_lt {n d a : Nat} (hn : 0 < n) (hp : (d, a) ∈ pairs n) :
    indexOf n (d, a) < n := by
  unfold pairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨e, hediv, hefiber⟩ := hp
  unfold fiber at hefiber
  rw [List.mem_map] at hefiber
  obtain ⟨b, hbfilter, hbeq⟩ := hefiber
  injection hbeq with hed hba
  subst e
  subst b
  have hdvd : d ∣ n := (mem_divisors hn).mp hediv
  have hfilter := List.mem_filter.mp hbfilter
  have hlt : a < d := List.mem_range.mp hfilter.1
  have hdpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) hlt
  have hdle : d ≤ n := Nat.le_of_dvd hn hdvd
  have hgpos : 0 < n / d := Nat.div_pos hdle hdpos
  have hdg : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have ha1le : a + 1 ≤ d := Nat.succ_le_of_lt hlt
  have hprodle : (a + 1) * (n / d) ≤ n := by
    have h := Nat.mul_le_mul_right (n / d) ha1le
    simpa [hdg] using h
  have hkpos : 0 < (a + 1) * (n / d) :=
    Nat.mul_pos (Nat.succ_pos a) hgpos
  unfold indexOf
  change (a + 1) * (n / d) - 1 < n
  omega

theorem pairs_length_eq (n : Nat) (hn : 0 < n) : (pairs n).length = n := by
  have hinj : ∀ p ∈ pairs n, ∀ q ∈ pairs n,
      indexOf n p = indexOf n q → p = q := by
    intro p hp q hq heq
    calc
      p = pairOf n (indexOf n p) := (pairOf_indexOf hn hp).symm
      _ = pairOf n (indexOf n q) := by rw [heq]
      _ = q := pairOf_indexOf hn hq
  have hmapnodup : ((pairs n).map (indexOf n)).Nodup :=
    map_nodup_of_inj (pairs_nodup n) hinj
  have hsub : ((pairs n).map (indexOf n)) ⊆ List.range n := by
    intro k hk
    rw [List.mem_map] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact List.mem_range.mpr (indexOf_lt hn hp)
  have hle1 : (pairs n).length ≤ n := by
    have := List.Nodup.length_le_of_subset hmapnodup hsub
    simpa using this
  have hFnodup : ((List.range n).map (pairOf n)).Nodup := by
    apply map_nodup_of_inj (List.nodup_range)
    intro k hk l hl heq
    have h := congrArg (indexOf n) heq
    rw [indexOf_pairOf hk, indexOf_pairOf hl] at h
    exact h
  have hFsub : ((List.range n).map (pairOf n)) ⊆ pairs n := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact pairOf_mem hk
  have hle2 : n ≤ (pairs n).length := by
    have := List.Nodup.length_le_of_subset hFnodup hFsub
    simpa using this
  exact Nat.le_antisymm hle1 hle2

/-- Euler's totient divisor-sum identity: for every positive `n`, the sum of
`Nat.totient d` over the positive divisors `d` of `n` is exactly `n`. -/
theorem euler_totient (n : Nat) (hn : 0 < n) :
    Nat.divisorSum Nat.totient n = n := by
  rw [← pairs_length n, pairs_length_eq n hn]

/-- The equivalent counting formulation: the number of pairs `(d, a)` with
`d ∣ n`, `a < d`, and `Nat.Coprime (a + 1) d` is `n`. -/
theorem euler_totient_pairs (n : Nat) (hn : 0 < n) : (pairs n).length = n :=
  pairs_length_eq n hn

/-! ## Executable edge-case checks

These concrete instances exercise the identity at small values, at a prime,
and at the boundary `n = 0`.  The negative checks confirm that the sum is not
silently equal to an adjacent value. -/

example : Nat.divisorSum Nat.totient 1 = 1 := by decide
example : Nat.divisorSum Nat.totient 2 = 2 := by decide
example : Nat.divisorSum Nat.totient 6 = 6 := by decide
example : Nat.divisorSum Nat.totient 12 = 12 := by decide
example : Nat.divisorSum Nat.totient 7 = 7 := by decide
example : Nat.divisorSum Nat.totient 0 = 0 := by decide
example : Nat.divisorSum Nat.totient 6 ≠ 5 := by decide
example : Nat.divisorSum Nat.totient 12 ≠ 11 := by decide
example : Nat.divisorSum Nat.totient 7 ≠ 6 := by decide

#print axioms euler_totient

end EulerTotient
