import Init
import Init.Omega
import Lean.Elab.Command

/-
# Mobius Inversion Formula

This file gives a self-contained, kernel-checked proof of the Mobius inversion
formula for arithmetic functions on the positive natural numbers.

For an arithmetic function `f : Nat → Int`, define the divisor zeta transform

  `g n = sum over d ∣ n of f d`.

Writing `mu` for the Mobius function, the inversion formula is

  `f n = sum over d ∣ n of mu d * g (n / d)`,

equivalently `f = mu * g` for Dirichlet convolution.

The development uses only Lean 4's core library, so it is checked by a plain
`lean lean/mobius_inversion.lean` invocation without Mathlib.  The Mobius
function is defined by its classical Dirichlet-inverse recursion:
`mu 1 = 1` and, for `n > 1`,
`mu n = - sum over proper divisors d of n of mu d`.
This makes the identity `sum over d ∣ n of mu d = [n = 1]` immediate from the
recursion.  Dirichlet convolution is then reindexed through the bijection on
pairs of divisors to obtain the inversion formula.

The Redblue companion files are `theorems/mobius_inversion.rbl`,
`modules/MobiusInversion.rbl`, and `tests/mobius_inversion_test.rbl`.
-/


namespace MobiusInversion

open Nat

def divisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (d ∣ n))

def properDivisors (n : Nat) : List Nat :=
  (List.range n).filter (fun d => decide (d ∣ n))

def divisorSum (f : Nat → Int) (n : Nat) : Int :=
  ((divisors n).map f).sum

def properDivisorSum (f : Nat → Int) (n : Nat) : Int :=
  ((properDivisors n).map f).sum

/-- The Mobius function, defined by the Dirichlet-inverse recursion. -/
noncomputable def mobius (n : Nat) : Int :=
  Nat.strongRecOn n (fun m ih =>
    if _hm0 : m = 0 then 0
    else if _hm1 : m = 1 then 1
    else - ((properDivisors m).map (fun d =>
      if h : d < m then ih d h else 0)).sum)

theorem mem_proper_of_lt {n d : Nat} (hd : d ∈ properDivisors n) : d < n := by
  have := (List.mem_filter.mp hd).1
  exact List.mem_range.mp this

theorem properDivisors_eq (n : Nat) : properDivisors n = (List.range n).filter (fun d => decide (d ∣ n)) := rfl

theorem mobius_eq (n : Nat) (hn : 0 < n) :
    mobius n = if n = 1 then 1 else - properDivisorSum mobius n := by
  unfold mobius
  rw [Nat.strongRecOn.eq_def]
  rw [WellFounded.fix_eq]
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  simp [hn0]
  by_cases h1 : n = 1
  · simp [h1]
  · simp only [h1, ite_false]
    congr 1
    unfold properDivisorSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    have hlt : d < n := mem_proper_of_lt hd
    simp [hlt]
    rw [Nat.strongRecOn.eq_def]

theorem mobius_zero : mobius 0 = 0 := by
  unfold mobius
  rw [Nat.strongRecOn.eq_def]
  rw [WellFounded.fix_eq]
  simp

theorem divisors_eq_proper_append (n : Nat) :
    divisors n = properDivisors n ++ [n] := by
  unfold divisors properDivisors
  rw [List.range_succ]
  rw [List.filter_append]
  congr 1
  simp [Nat.dvd_refl]

theorem divisorSum_mobius_eq_indicator (n : Nat) :
    divisorSum mobius n = if n = 1 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [divisorSum, divisors, mobius_zero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [divisorSum, divisors_eq_proper_append, List.map_append, List.sum_append]
    rw [List.map_singleton, List.sum_singleton]
    rw [mobius_eq n hpos]
    by_cases h1 : n = 1
    · subst n
      simp [properDivisors]
    · simp [h1, properDivisorSum, Int.add_right_neg]

/-- A permutation-invariant sum for integer-valued lists. -/
theorem perm_sum_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => simp
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons, Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- Folding a sum over a flattened list as a sum of inner sums. -/
theorem sum_flatMap_int {α : Type} (l : List α) (f : α → List Int) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Distributivity of integer multiplication over a list sum. -/
theorem mul_list_sum_int (a : Int) (l : List Int) :
    a * l.sum = (l.map (fun x => a * x)).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [List.sum_cons, Int.mul_add, ih]

/-- Factoring an integer out of a list sum on the right. -/
theorem list_sum_mul_int (l : List Int) (a : Int) :
    (l.map (fun x => x * a)).sum = l.sum * a := by
  induction l with
  | nil => simp
  | cons x t ih => simp [List.sum_cons, Int.add_mul, ih]

/-- A list all of whose entries are zero has zero sum. -/
theorem sum_eq_zero_of_forall {l : List Int} (h : ∀ x, x ∈ l → x = 0) : l.sum = 0 := by
  induction l with
  | nil => simp
  | cons x t ih =>
      rw [List.sum_cons, h x (by simp)]
      rw [ih (fun y hy => h y (by simp [hy]))]
      simp

/-- A mapped list whose entries all vanish has zero sum. -/
theorem sum_map_eq_zero {α : Type} (l : List α) (f : α → Int)
    (h : ∀ a, a ∈ l → f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, h a (by simp)]
      rw [ih (fun b hb => h b (by simp [hb]))]
      simp

theorem divisors_nodup (n : Nat) : (divisors n).Nodup := by
  unfold divisors
  exact List.filter_sublist.nodup (List.nodup_range)

theorem mem_divisors {n d : Nat} (hn : 0 < n) :
    d ∈ divisors n ↔ d ∣ n := by
  unfold divisors
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_iff.mpr (Nat.le_of_dvd hn h), h⟩

theorem mem_divisors_pos {n d : Nat} (hn : 0 < n) (h : d ∈ divisors n) : 0 < d :=
  Nat.pos_of_dvd_of_pos ((mem_divisors hn).mp h) hn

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

theorem div_dvd_map_injective {n d : Nat} (hn : 0 < n) (hd : d ∈ divisors n) :
    n / (n / d) = d := by
  have hdvd : d ∣ n := (mem_divisors hn).mp hd
  exact Nat.div_div_self hdvd (Nat.ne_of_gt hn)

theorem mem_divisors_div {n d : Nat} (hn : 0 < n) (hd : d ∈ divisors n) :
    n / d ∈ divisors n := by
  have hdvd : d ∣ n := (mem_divisors hn).mp hd
  exact (mem_divisors hn).mpr (Nat.div_dvd_of_dvd hdvd)

theorem divisors_map_div_perm (n : Nat) (hn : 0 < n) :
    ((divisors n).map (fun d => n / d)).Perm (divisors n) := by
  have hmapnodup : ((divisors n).map (fun d => n / d)).Nodup := by
    apply map_nodup_of_inj (divisors_nodup n)
    intro a ha b hb heq
    calc
      a = n / (n / a) := (div_dvd_map_injective hn ha).symm
      _ = n / (n / b) := by rw [heq]
      _ = b := div_dvd_map_injective hn hb
  have hmem : ∀ a, a ∈ (divisors n).map (fun d => n / d) ↔ a ∈ divisors n := by
    intro a
    constructor
    · intro ha
      rw [List.mem_map] at ha
      obtain ⟨d, hd, rfl⟩ := ha
      exact mem_divisors_div hn hd
    · intro ha
      rw [List.mem_map]
      exact ⟨n / a, mem_divisors_div hn ha, div_dvd_map_injective hn ha⟩
  exact (List.perm_ext_iff_of_nodup hmapnodup (divisors_nodup n)).mpr hmem

theorem divisorSum_comp_div (f : Nat → Int) (n : Nat) (hn : 0 < n) :
    ((divisors n).map (fun d => f (n / d))).sum = divisorSum f n := by
  have hp0 := List.Perm.map f (divisors_map_div_perm n hn)
  rw [List.map_map] at hp0
  have hp : ((divisors n).map (fun d => f (n / d))).Perm ((divisors n).map f) := hp0
  simpa [divisorSum] using perm_sum_int hp

def divisorPairsL (n : Nat) : List (Nat × Nat) :=
  (divisors n).flatMap (fun d => (divisors (n / d)).map (fun e => (d, e)))

def divisorPairsR (n : Nat) : List (Nat × Nat) :=
  (divisors n).flatMap (fun e => (divisors (n / e)).map (fun d => (d, e)))

theorem mem_divisorPairsL {n a b : Nat} (hn : 0 < n) :
    (a, b) ∈ divisorPairsL n ↔ a ∣ n ∧ b ∣ n / a := by
  constructor
  · intro h
    unfold divisorPairsL at h
    rw [List.mem_flatMap] at h
    obtain ⟨d, hd, h2⟩ := h
    rw [List.mem_map] at h2
    obtain ⟨e, he, heq⟩ := h2
    injection heq with hda heb
    subst a
    subst b
    have hdvd : d ∣ n := (mem_divisors hn).mp hd
    have hdpos : 0 < d := mem_divisors_pos hn hd
    have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
    exact ⟨hdvd, (mem_divisors hndpos).mp he⟩
  · intro ⟨ha, hb⟩
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hn
    have hnha : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn ha) hapos
    unfold divisorPairsL
    rw [List.mem_flatMap]
    exact ⟨a, (mem_divisors hn).mpr ha,
      List.mem_map.mpr ⟨b, (mem_divisors hnha).mpr hb, rfl⟩⟩

theorem mem_divisorPairsR {n a b : Nat} (hn : 0 < n) :
    (a, b) ∈ divisorPairsR n ↔ b ∣ n ∧ a ∣ n / b := by
  constructor
  · intro h
    unfold divisorPairsR at h
    rw [List.mem_flatMap] at h
    obtain ⟨d, hd, h2⟩ := h
    rw [List.mem_map] at h2
    obtain ⟨e, he, heq⟩ := h2
    injection heq with hda heb
    subst a
    subst b
    have hdvd : d ∣ n := (mem_divisors hn).mp hd
    have hdpos : 0 < d := mem_divisors_pos hn hd
    have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
    exact ⟨hdvd, (mem_divisors hndpos).mp he⟩
  · intro ⟨hb, ha⟩
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hn
    have hnha : 0 < n / b := Nat.div_pos (Nat.le_of_dvd hn hb) hbpos
    unfold divisorPairsR
    rw [List.mem_flatMap]
    exact ⟨b, (mem_divisors hn).mpr hb,
      List.mem_map.mpr ⟨a, (mem_divisors hnha).mpr ha, rfl⟩⟩

theorem mem_divisorPairs_swap {n a b : Nat} (hn : 0 < n) :
    (a, b) ∈ divisorPairsL n ↔ (a, b) ∈ divisorPairsR n := by
  rw [mem_divisorPairsL hn, mem_divisorPairsR hn]
  constructor
  · intro ⟨ha, hb⟩
    have hbn : b ∣ n := Nat.dvd_trans hb (Nat.div_dvd_of_dvd ha)
    have hmul : a * b ∣ n := (Nat.dvd_div_iff_mul_dvd ha).mp hb
    exact ⟨hbn, (Nat.dvd_div_iff_mul_dvd hbn).mpr (by rwa [Nat.mul_comm])⟩
  · intro ⟨hb, ha⟩
    have han : a ∣ n := Nat.dvd_trans ha (Nat.div_dvd_of_dvd hb)
    have hmul : b * a ∣ n := (Nat.dvd_div_iff_mul_dvd hb).mp ha
    exact ⟨han, (Nat.dvd_div_iff_mul_dvd han).mpr (by rwa [Nat.mul_comm])⟩

theorem divisorPairsL_nodup (n : Nat) (_hn : 0 < n) : (divisorPairsL n).Nodup := by
  unfold divisorPairsL
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro d _
    apply List.Pairwise.map (R := (· ≠ ·)) (f := fun e => (d, e))
    · intro e₁ e₂ hne heq
      exact hne (congrArg Prod.snd heq)
    · exact List.nodup_iff_pairwise_ne.mp (divisors_nodup (n / d))
  · refine List.Pairwise.imp_of_mem (l := divisors n) ?_
      (List.nodup_iff_pairwise_ne.mp (divisors_nodup n))
    intro d₁ d₂ _ _ hne p hp q hq hpq
    rw [List.mem_map] at hp hq
    obtain ⟨e₁, _, hp_eq⟩ := hp
    obtain ⟨e₂, _, hq_eq⟩ := hq
    apply hne
    calc
      d₁ = p.1 := by rw [← hp_eq]
      _ = q.1 := congrArg Prod.fst hpq
      _ = d₂ := by rw [← hq_eq]

theorem divisorPairsR_nodup (n : Nat) (_hn : 0 < n) : (divisorPairsR n).Nodup := by
  unfold divisorPairsR
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro d _
    apply List.Pairwise.map (R := (· ≠ ·)) (f := fun e => (e, d))
    · intro e₁ e₂ hne heq
      exact hne (congrArg Prod.fst heq)
    · exact List.nodup_iff_pairwise_ne.mp (divisors_nodup (n / d))
  · refine List.Pairwise.imp_of_mem (l := divisors n) ?_
      (List.nodup_iff_pairwise_ne.mp (divisors_nodup n))
    intro d₁ d₂ _ _ hne p hp q hq hpq
    rw [List.mem_map] at hp hq
    obtain ⟨e₁, _, hp_eq⟩ := hp
    obtain ⟨e₂, _, hq_eq⟩ := hq
    apply hne
    calc
      d₁ = p.2 := by rw [← hp_eq]
      _ = q.2 := congrArg Prod.snd hpq
      _ = d₂ := by rw [← hq_eq]

theorem divisorPairsL_perm_R (n : Nat) (hn : 0 < n) :
    (divisorPairsL n).Perm (divisorPairsR n) := by
  exact (List.perm_ext_iff_of_nodup (divisorPairsL_nodup n hn)
    (divisorPairsR_nodup n hn)).mpr
    (fun p => mem_divisorPairs_swap hn)

theorem sum_pair_L (F : Nat → Nat → Int) (n : Nat) (_hn : 0 < n) :
    ((divisorPairsL n).map (fun p => F p.1 p.2)).sum =
      ((divisors n).map (fun d => ((divisors (n / d)).map (fun e => F d e)).sum)).sum := by
  unfold divisorPairsL
  rw [List.map_flatMap]
  have hinner : ∀ a, (List.map (fun p => F p.1 p.2)
        ((divisors (n / a)).map (fun e => (a, e)))) =
      (divisors (n / a)).map (fun e => F a e) := by
    intro a
    rw [List.map_map]
    rfl
  rw [sum_flatMap_int]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [hinner a]

theorem sum_pair_R (F : Nat → Nat → Int) (n : Nat) (_hn : 0 < n) :
    ((divisorPairsR n).map (fun p => F p.1 p.2)).sum =
      ((divisors n).map (fun e => ((divisors (n / e)).map (fun d => F d e)).sum)).sum := by
  unfold divisorPairsR
  rw [List.map_flatMap]
  have hinner : ∀ a, (List.map (fun p => F p.1 p.2)
        ((divisors (n / a)).map (fun e => (e, a)))) =
      (divisors (n / a)).map (fun e => F e a) := by
    intro a
    rw [List.map_map]
    rfl
  rw [sum_flatMap_int]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [hinner a]

theorem pair_sum_swap (F : Nat → Nat → Int) (n : Nat) (hn : 0 < n) :
    ((divisors n).map (fun d => ((divisors (n / d)).map (fun e => F d e)).sum)).sum =
      ((divisors n).map (fun e => ((divisors (n / e)).map (fun d => F d e)).sum)).sum := by
  rw [← sum_pair_L F n hn, ← sum_pair_R F n hn]
  exact perm_sum_int (List.Perm.map (fun p => F p.1 p.2) (divisorPairsL_perm_R n hn))

def zeta (_ : Nat) : Int := 1

def epsilon (n : Nat) : Int := if n = 1 then 1 else 0

/-- Dirichlet convolution: `(f * g) n = sum over d ∣ n of f d * g (n / d)`. -/
def dirichlet (f g : Nat → Int) (n : Nat) : Int :=
  ((divisors n).map (fun d => f d * g (n / d))).sum

theorem zeta_dirichlet (f : Nat → Int) (n : Nat) (hn : 0 < n) :
    dirichlet zeta f n = divisorSum f n := by
  unfold dirichlet zeta divisorSum
  have hmap : ((divisors n).map (fun d => (1 : Int) * f (n / d))) =
      ((divisors n).map (fun d => f (n / d))) := by
    apply List.map_congr_left
    intro d _
    simp
  rw [hmap]
  exact divisorSum_comp_div f n hn

theorem indicator_sum (f : Nat → Int) (n : Nat) (hn : 0 < n) :
    ((divisors n).map (fun e => (if n / e = 1 then (1 : Int) else 0) * f e)).sum = f n := by
  rw [divisors_eq_proper_append, List.map_append, List.sum_append]
  rw [List.map_singleton, List.sum_singleton]
  have hproper : ((properDivisors n).map
      (fun e => (if n / e = 1 then (1 : Int) else 0) * f e)).sum = 0 := by
    apply sum_map_eq_zero
    intro e he
    have hedvd : e ∣ n := of_decide_eq_true (List.mem_filter.mp he).2
    have hediv : e ∈ divisors n := (mem_divisors hn).mpr hedvd
    have hlt : e < n := by
      unfold properDivisors at he
      exact List.mem_range.mp (List.mem_filter.mp he).1
    have hne : n / e ≠ 1 := by
      intro h
      have hm := Nat.mul_div_cancel' hedvd
      rw [h] at hm
      omega
    simp [hne]
  rw [hproper]
  simp [Nat.div_self hn]

theorem mobius_inversion_apply (f g : Nat → Int)
    (h : ∀ n, 0 < n → g n = divisorSum f n)
    (n : Nat) (hn : 0 < n) :
    dirichlet mobius g n = f n := by
  unfold dirichlet
  have hg : ((divisors n).map (fun d => mobius d * g (n / d))).sum =
      ((divisors n).map (fun d => mobius d * ((divisors (n / d)).map f).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    have hdvd : d ∣ n := (mem_divisors hn).mp hd
    have hdpos : 0 < d := mem_divisors_pos hn hd
    have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
    rw [h (n / d) hndpos]
    rfl
  rw [hg]
  have hdist : ((divisors n).map (fun d => mobius d * ((divisors (n / d)).map f).sum)).sum =
      ((divisors n).map (fun d => ((divisors (n / d)).map (fun e => mobius d * f e)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro d _
    rw [mul_list_sum_int, List.map_map]
    rfl
  rw [hdist]
  rw [pair_sum_swap (fun d e => mobius d * f e) n hn]
  have hfac : ((divisors n).map (fun e => ((divisors (n / e)).map (fun d => mobius d * f e)).sum)).sum =
      ((divisors n).map (fun e => divisorSum mobius (n / e) * f e)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    change (List.map ((fun x => x * f e) ∘ mobius) (divisors (n / e))).sum =
      divisorSum mobius (n / e) * f e
    rw [← List.map_map]
    rw [list_sum_mul_int]
    rfl
  rw [hfac]
  have hind : ((divisors n).map (fun e => divisorSum mobius (n / e) * f e)).sum =
      ((divisors n).map (fun e => (if n / e = 1 then (1 : Int) else 0) * f e)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    rw [divisorSum_mobius_eq_indicator (n / e)]
  rw [hind]
  exact indicator_sum f n hn

theorem mobius_inversion (f g : Nat → Int)
    (h : ∀ n, 0 < n → g n = divisorSum f n) :
    ∀ n, 0 < n → f n = dirichlet mobius g n := by
  intro n hn
  exact (mobius_inversion_apply f g h n hn).symm



/-- `sum over d ∣ n of mu d` is the Dirichlet identity `[n = 1]`. -/
theorem sum_mobius_divisors (n : Nat) :
    divisorSum mobius n = if n = 1 then 1 else 0 :=
  divisorSum_mobius_eq_indicator n

theorem mobius_conv_zeta (n : Nat) :
    dirichlet mobius zeta n = epsilon n := by
  by_cases hn : n = 0
  · subst n
    simp [dirichlet, zeta, epsilon, divisors, mobius_zero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    unfold dirichlet zeta epsilon
    have hmap : ((divisors n).map (fun d => mobius d * (1 : Int))) =
        ((divisors n).map mobius) := by
      apply List.map_congr_left
      intro d _
      simp
    rw [hmap]
    rw [← divisorSum]
    rw [sum_mobius_divisors n]

/-! ## Executable edge-case checks -/

example : mobius 1 = 1 := by
  rw [mobius_eq 1 (by decide)]
  simp

example : divisorSum mobius 1 = 1 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 2 = 0 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 6 = 0 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 12 = 0 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 7 = 0 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 0 = 0 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 6 ≠ 1 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 12 ≠ 1 := by
  rw [sum_mobius_divisors]
  decide

example : divisorSum mobius 7 ≠ 1 := by
  rw [sum_mobius_divisors]
  decide

#print axioms mobius_inversion
#print axioms sum_mobius_divisors
#print axioms mobius_conv_zeta

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``MobiusInversion.mobius_inversion, ``MobiusInversion.sum_mobius_divisors,
     ``MobiusInversion.mobius_conv_zeta]
  for target in targets do
    let axioms ← Lean.collectAxioms target
    let mut unexpected := []
    for ax in axioms do
      unless allowed.contains ax do
        unexpected := ax :: unexpected
    unless unexpected.isEmpty do
      throwError m!"{target} depends on unexpected axioms: {unexpected}"


end MobiusInversion
