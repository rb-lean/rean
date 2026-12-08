import Init
import Init.Omega
import Lean.Elab.Command

/-!
# Euler's Theorem for Modular Exponentiation

This file gives a self-contained, kernel-checked proof that for all natural
numbers `a` and `n` with `Nat.Coprime a n` and `0 < n`,

  `a ^ Nat.totient n ≡ 1 (mod n)`.

The reduced residue list is the list of `k` in `List.range n` for which
`Nat.Coprime (k + 1) n` holds, exactly as in `lean/euler_totient.lean`.
Multiplication by `a` permutes this list modulo `n`; multiplying the residues
therefore gives

  `a ^ Nat.totient n * P = P (mod n)`

where `P` is the product of the reduced residues.  Since `P` is coprime to `n`
it can be cancelled, yielding the conclusion.  Everything is proved against
Lean 4's core library, so `lean lean/euler_theorem.lean` suffices.

The Redblue companion files are `theorems/euler_theorem.rb`,
`modules/EulerTheorem.rb`, and `tests/euler_theorem_test.rb`.
-/

namespace Nat

/-- Euler's totient function: the number of `k` with `0 ≤ k < n` and
`Nat.Coprime (k + 1) n`, i.e. the number of residues in `{1, …, n}` that are
coprime to `n`. -/
def totient (n : Nat) : Nat :=
  ((List.range n).filter (fun k => decide (Nat.Coprime (k + 1) n))).length

/-- Modular equality of natural numbers: `a` and `b` have the same remainder
on division by `n`.  This is the core-library analogue of Mathlib's
`Nat.ModEq`. -/
def ModEq (n a b : Nat) : Prop := a % n = b % n

end Nat

namespace EulerTheorem

open Nat

/-- The reduced residue indices of `n`: those `k < n` whose successor `k + 1`
is coprime to `n`. -/
def reducedResidues (n : Nat) : List Nat :=
  (List.range n).filter (fun k => decide (Nat.Coprime (k + 1) n))

/-- The product of the reduced residues `k + 1` for `k` in the reduced residue
index list. -/
def residueProduct (n : Nat) : Nat :=
  (reducedResidues n).map (fun k => k + 1) |>.prod

/-- The index of the residue `a * (k + 1)` modulo `n`, using the shifted
representation in which the residue `r` is stored as the index `r - 1`. -/
def mulIndex (a n k : Nat) : Nat := (a * (k + 1)) % n - 1

theorem reducedResidues_nodup (n : Nat) : (reducedResidues n).Nodup := by
  unfold reducedResidues
  exact List.filter_sublist.nodup List.nodup_range

theorem mem_reducedResidues {n k : Nat} :
    k ∈ reducedResidues n ↔
      k < n ∧ Nat.Coprime (k + 1) n := by
  unfold reducedResidues
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- Congruence of natural numbers passes to remainders: if `x` is coprime to
`n`, then so is `x % n`. -/
theorem coprime_mod_left {x n : Nat} (h : Nat.Coprime x n) :
    Nat.Coprime (x % n) n := by
  rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
  have hx : x % n + (x / n) * n = x := by
    rw [Nat.mul_comm (x / n) n, Nat.mod_add_div]
  calc
    Nat.gcd (x % n) n = Nat.gcd (x % n + (x / n) * n) n := by
      rw [Nat.gcd_add_mul_right_left]
    _ = Nat.gcd x n := by rw [hx]
    _ = 1 := h

/-- Products are equal modulo `n` when corresponding factors are. -/
theorem prod_mod_eq_of_forall {n : Nat} {l : List Nat} {f g : Nat → Nat}
    (h : ∀ x, x ∈ l → f x % n = g x % n) :
    (l.map f).prod % n = (l.map g).prod % n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : f x % n = g x % n := h x (by simp)
    have htail : ∀ y, y ∈ xs → f y % n = g y % n :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih' := ih htail
    simp only [List.map, List.prod_cons]
    rw [Nat.mul_mod, Nat.mul_mod, hx, ih']
    simp

/-- Pulling a scalar factor out of a list product. -/
theorem prod_map_mul_const (a : Nat) (l : List Nat) (h : Nat → Nat) :
    (l.map (fun k => a * h k)).prod = a ^ l.length * (l.map h).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Nat.pow_succ]
    grind

/-- The product of a list of numbers coprime to `n` is coprime to `n`. -/
theorem coprime_prod_map_succ (n : Nat) :
    ∀ {l : List Nat}, (∀ k, k ∈ l → Nat.Coprime (k + 1) n) →
      Nat.Coprime (l.map (fun k => k + 1)).prod n
  | [], _ => by simp
  | k :: t, h => by
    simp only [List.map, List.prod_cons]
    exact (h k (by simp)).mul_left
      (coprime_prod_map_succ n (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- A list without duplicates that is a subset of another list of the same
length is a permutation of it. -/
theorem perm_of_nodup_subset_length {α : Type} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hsub : l₁ ⊆ l₂) (hlen : l₁.length = l₂.length) : l₁.Perm l₂ := by
  rw [List.perm_ext_iff_of_nodup h₁ h₂]
  intro a
  constructor
  · intro h; exact hsub h
  · intro ha
    by_cases ha1 : a ∈ l₁
    · exact ha1
    · have hsub' : l₁ ⊆ l₂.erase a := by
        intro x hx
        have hxa : x ≠ a := by
          intro h; exact ha1 (h ▸ hx)
        exact (List.mem_erase_of_ne hxa).2 (hsub hx)
      have hle := List.Nodup.length_le_of_subset h₁ hsub'
      have herase : (l₂.erase a).length = l₂.length - 1 :=
        List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := by
        cases l₂ with
        | nil => simp at ha
        | cons _ _ => simp
      omega

/-- Mapping an injective function over a duplicate-free list preserves
duplicate-freeness. -/
theorem nodup_map_of_inj {f : Nat → Nat} {l : List Nat}
    (hnd : l.Nodup)
    (hinj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) :
    (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne] at hnd ⊢
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem
    (fun ha hb hne heq => hne (hinj _ ha _ hb heq)) hnd

/-- If `x % n = y % n` and `x ≤ y`, then `n` divides `y - x`. -/
theorem dvd_sub_of_mod_eq {n x y : Nat} (h : x % n = y % n) (hxy : x ≤ y) :
    n ∣ y - x := by
  have hx : n ∣ x - x % n := Nat.dvd_sub_mod x
  have hy : n ∣ y - y % n := Nat.dvd_sub_mod y
  have hmx : x % n ≤ x := Nat.mod_le x n
  have hmy : y % n ≤ y := Nat.mod_le y n
  have key : y - x = (y - y % n) - (x - x % n) := by omega
  rw [key]
  exact Nat.dvd_sub hy hx

/-- If `n` divides `y - x` and `x ≤ y`, then `x` and `y` have the same
remainder modulo `n`. -/
theorem mod_eq_of_dvd_sub {n x y : Nat} (h : n ∣ y - x) (hxy : x ≤ y) :
    x % n = y % n := by
  have hy : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
  rw [hy, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]

/-- Right cancellation in modular arithmetic when the common factor is
coprime to the modulus. -/
theorem mod_eq_of_mul_mod_eq_left {n P x y : Nat}
    (hcop : Nat.Coprime P n) (h : (P * x) % n = (P * y) % n) :
    x % n = y % n := by
  rcases Nat.le_total x y with hxy | hyx
  · have hle : P * x ≤ P * y := Nat.mul_le_mul_left P hxy
    have hdvd : n ∣ (P * y) - (P * x) := dvd_sub_of_mod_eq h hle
    have hdvd' : n ∣ P * (y - x) := by
      rwa [← Nat.mul_sub_left_distrib] at hdvd
    have hdvd'' : n ∣ y - x := (hcop.symm).dvd_of_dvd_mul_left hdvd'
    exact mod_eq_of_dvd_sub hdvd'' hxy
  · have hle : P * y ≤ P * x := Nat.mul_le_mul_left P hyx
    have hdvd : n ∣ (P * x) - (P * y) := dvd_sub_of_mod_eq h.symm hle
    have hdvd' : n ∣ P * (x - y) := by
      rwa [← Nat.mul_sub_left_distrib] at hdvd
    have hdvd'' : n ∣ x - y := (hcop.symm).dvd_of_dvd_mul_left hdvd'
    exact (mod_eq_of_dvd_sub hdvd'' hyx).symm

/-- The index `(a * (k + 1)) % n - 1` again belongs to the reduced residue
list, provided `1 < n` and `a` is coprime to `n`. -/
theorem mulIndex_mem {a n k : Nat} (hcop : Nat.Coprime a n) (hn : 1 < n)
    (hk : k ∈ reducedResidues n) : mulIndex a n k ∈ reducedResidues n := by
  rw [mem_reducedResidues] at hk ⊢
  obtain ⟨hklt, hkcop⟩ := hk
  let v := (a * (k + 1)) % n
  have hvlt : v < n := Nat.mod_lt _ (by omega)
  have hmulcop : Nat.Coprime (a * (k + 1)) n := hcop.mul_left hkcop
  have hvpos : 0 < v := by
    by_cases hv : 0 < v
    · exact hv
    · have hv0 : v = 0 := by omega
      have hdvd : n ∣ a * (k + 1) := Nat.dvd_of_mod_eq_zero hv0
      have hndvd : n ∣ k + 1 := (hcop.symm).dvd_of_dvd_mul_left hdvd
      have hg : Nat.gcd (k + 1) n = n := Nat.gcd_eq_right hndvd
      have hg1 : Nat.gcd (k + 1) n = 1 := Nat.coprime_iff_gcd_eq_one.mp hkcop
      omega
  have hsucc : mulIndex a n k + 1 = v := by
    unfold mulIndex
    omega
  constructor
  · unfold mulIndex
    omega
  · rw [hsucc]
    exact coprime_mod_left hmulcop

/-- Multiplication by `a` is injective on reduced residue indices modulo `n`,
for `1 < n` and `a` coprime to `n`. -/
theorem mulIndex_inj {a n k l : Nat} (hcop : Nat.Coprime a n) (hn : 1 < n)
    (hk : k ∈ reducedResidues n) (hl : l ∈ reducedResidues n)
    (heq : mulIndex a n k = mulIndex a n l) : k = l := by
  rw [mem_reducedResidues] at hk hl
  obtain ⟨hklt, hkcop⟩ := hk
  obtain ⟨hllt, hlcop⟩ := hl
  let vk := (a * (k + 1)) % n
  let vl := (a * (l + 1)) % n
  have hvkpos : 0 < vk := by
    by_cases hv : 0 < vk
    · exact hv
    · have hvk0 : vk = 0 := by omega
      have hdvd : n ∣ a * (k + 1) := Nat.dvd_of_mod_eq_zero hvk0
      have hndvd : n ∣ k + 1 := (hcop.symm).dvd_of_dvd_mul_left hdvd
      have hg : Nat.gcd (k + 1) n = n := Nat.gcd_eq_right hndvd
      have hg1 : Nat.gcd (k + 1) n = 1 := Nat.coprime_iff_gcd_eq_one.mp hkcop
      omega
  have hvlpos : 0 < vl := by
    by_cases hv : 0 < vl
    · exact hv
    · have hvl0 : vl = 0 := by omega
      have hdvd : n ∣ a * (l + 1) := Nat.dvd_of_mod_eq_zero hvl0
      have hndvd : n ∣ l + 1 := (hcop.symm).dvd_of_dvd_mul_left hdvd
      have hg : Nat.gcd (l + 1) n = n := Nat.gcd_eq_right hndvd
      have hg1 : Nat.gcd (l + 1) n = 1 := Nat.coprime_iff_gcd_eq_one.mp hlcop
      omega
  have hv : vk = vl := by
    unfold mulIndex at heq
    omega
  have hle_total : k + 1 ≤ l + 1 ∨ l + 1 ≤ k + 1 := Nat.le_total _ _
  have hmod : (a * (k + 1)) % n = (a * (l + 1)) % n := hv
  rcases hle_total with hkl | hlk
  · have hdvd : n ∣ (a * (l + 1)) - (a * (k + 1)) :=
      dvd_sub_of_mod_eq hmod (Nat.mul_le_mul_left a hkl)
    have hdvd' : n ∣ a * ((l + 1) - (k + 1)) := by
      rwa [← Nat.mul_sub_left_distrib] at hdvd
    have hdvd'' : n ∣ (l + 1) - (k + 1) :=
      (hcop.symm).dvd_of_dvd_mul_left hdvd'
    have hdiff_lt : (l + 1) - (k + 1) < n := by omega
    have hzero : (l + 1) - (k + 1) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd'' hdiff_lt
    omega
  · have hdvd : n ∣ (a * (k + 1)) - (a * (l + 1)) :=
      dvd_sub_of_mod_eq hmod.symm (Nat.mul_le_mul_left a hlk)
    have hdvd' : n ∣ a * ((k + 1) - (l + 1)) := by
      rwa [← Nat.mul_sub_left_distrib] at hdvd
    have hdvd'' : n ∣ (k + 1) - (l + 1) :=
      (hcop.symm).dvd_of_dvd_mul_left hdvd'
    have hdiff_lt : (k + 1) - (l + 1) < n := by omega
    have hzero : (k + 1) - (l + 1) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd'' hdiff_lt
    omega

/-- Multiplication by `a` permutes the reduced residue indices modulo `n`. -/
theorem mulIndex_perm {a n : Nat} (hcop : Nat.Coprime a n) (hn : 1 < n) :
    ((reducedResidues n).map (mulIndex a n)).Perm (reducedResidues n) := by
  have hnd := reducedResidues_nodup n
  have hmem : ∀ k, k ∈ reducedResidues n →
      mulIndex a n k ∈ reducedResidues n :=
    fun k hk => mulIndex_mem hcop hn hk
  have hinj : ∀ k, k ∈ reducedResidues n →
      ∀ l, l ∈ reducedResidues n →
        mulIndex a n k = mulIndex a n l → k = l :=
    fun k hk l hl heq => mulIndex_inj hcop hn hk hl heq
  have hnd_img := nodup_map_of_inj hnd hinj
  have hsub : (reducedResidues n).map (mulIndex a n) ⊆ reducedResidues n := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact hmem k hk
  have hlen : ((reducedResidues n).map (mulIndex a n)).length =
      (reducedResidues n).length := List.length_map _
  exact perm_of_nodup_subset_length hnd_img hnd hsub hlen

/-- The product of the reduced residues is coprime to `n`. -/
theorem residueProduct_coprime (n : Nat) :
    Nat.Coprime (residueProduct n) n := by
  unfold residueProduct
  apply coprime_prod_map_succ
  intro k hk
  exact (mem_reducedResidues.mp hk).2

/-- Euler's Theorem for modular exponentiation. -/
theorem euler_theorem (a n : Nat) (hcop : Nat.Coprime a n) (hn : 0 < n) :
    Nat.ModEq n (a ^ Nat.totient n) 1 := by
  by_cases hn1 : n = 1
  · subst n
    simp [Nat.ModEq, Nat.mod_one]
  · have hn1' : 1 < n := by omega
    let r := reducedResidues n
    let P := residueProduct n
    let g : Nat → Nat := fun k => a * (k + 1) % n
    let f : Nat → Nat := mulIndex a n
    have hnd : r.Nodup := reducedResidues_nodup n
    have hmem : ∀ k, k ∈ r → f k ∈ r :=
      fun k hk => mulIndex_mem hcop hn1' hk
    have hinj : ∀ k, k ∈ r → ∀ l, l ∈ r → f k = f l → k = l :=
      fun k hk l hl heq => mulIndex_inj hcop hn1' hk hl heq
    have hnd_img : (r.map f).Nodup := nodup_map_of_inj hnd hinj
    have hsub : r.map f ⊆ r := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact hmem k hk
    have hlen : (r.map f).length = r.length := List.length_map _
    have hperm_f : (r.map f).Perm r :=
      perm_of_nodup_subset_length hnd_img hnd hsub hlen
    have hfg : ∀ k, k ∈ r → f k + 1 = g k := by
      intro k hk
      have hk' := mem_reducedResidues.mp hk
      obtain ⟨hklt, hkcop⟩ := hk'
      let v := a * (k + 1) % n
      have hvpos : 0 < v := by
        by_cases hv : 0 < v
        · exact hv
        · have hv0 : v = 0 := by omega
          have hdvd : n ∣ a * (k + 1) := Nat.dvd_of_mod_eq_zero hv0
          have hndvd : n ∣ k + 1 := (hcop.symm).dvd_of_dvd_mul_left hdvd
          have hg : Nat.gcd (k + 1) n = n := Nat.gcd_eq_right hndvd
          have hg1 : Nat.gcd (k + 1) n = 1 :=
            Nat.coprime_iff_gcd_eq_one.mp hkcop
          omega
      unfold f mulIndex g
      omega
    have hperm_g : (r.map g).Perm (r.map (fun k => k + 1)) := by
      have hp := hperm_f.map Nat.succ
      have hleft : (r.map f).map Nat.succ = r.map g := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k hk
        exact hfg k hk
      simpa [hleft] using hp
    have hprod_g : (r.map g).prod = P := by
      unfold P residueProduct
      exact List.Perm.prod_nat hperm_g
    have hmod_g : (r.map g).prod % n =
        (r.map (fun k => a * (k + 1))).prod % n := by
      apply prod_mod_eq_of_forall
      intro k hk
      unfold g
      rw [Nat.mod_mod]
    have hfactor : (r.map (fun k => a * (k + 1))).prod =
        a ^ r.length * P := by
      unfold P residueProduct
      exact prod_map_mul_const a r (fun k => k + 1)
    have hP : (a ^ r.length * P) % n = P % n := by
      calc
        (a ^ r.length * P) % n =
            (r.map (fun k => a * (k + 1))).prod % n := by
              rw [← hfactor]
        _ = (r.map g).prod % n := hmod_g.symm
        _ = P % n := by rw [hprod_g]
    have hPcop : Nat.Coprime P n := residueProduct_coprime n
    have hP' : (P * a ^ r.length) % n = (P * 1) % n := by
      rw [Nat.mul_one, Nat.mul_comm P (a ^ r.length)]
      exact hP
    have hcancel : (a ^ r.length) % n = 1 % n :=
      mod_eq_of_mul_mod_eq_left hPcop hP'
    simpa [Nat.ModEq, Nat.totient, reducedResidues, r] using hcancel

/-- Executable checks of the conclusion at small moduli. -/
example : Nat.ModEq 6 (5 ^ Nat.totient 6) 1 :=
  euler_theorem 5 6 (by decide) (by decide)
example : Nat.ModEq 7 (3 ^ Nat.totient 7) 1 :=
  euler_theorem 3 7 (by decide) (by decide)
example : Nat.ModEq 12 (5 ^ Nat.totient 12) 1 :=
  euler_theorem 5 12 (by decide) (by decide)
example : Nat.ModEq 10 (3 ^ Nat.totient 10) 1 :=
  euler_theorem 3 10 (by decide) (by decide)

#print axioms euler_theorem

/- Fail compilation if the main theorem depends on axioms beyond the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).  This
rejects unproven placeholders and locally declared nonstandard axioms. -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``EulerTheorem.euler_theorem
  let mut unexpected := []
  for ax in axioms do
    unless allowed.contains ax do
      unexpected := ax :: unexpected
  unless unexpected.isEmpty do
    throwError m!"euler_theorem depends on unexpected axioms: {unexpected}"

end EulerTheorem
