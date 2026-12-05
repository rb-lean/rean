import Init

/-!
# Lagrange's Subgroup Index Theorem

This file gives a self-contained, kernel-checked proof of Lagrange's theorem
for finite groups: for every subgroup `H` of a finite group `G`, the order of
`H` times the index of `H` equals the order of `G`.

The development uses only Lean 4's core library.  A finite group of order `n`
is represented by its multiplication table on `Fin n`, together with the usual
group laws.  A subgroup is represented by a Boolean membership predicate that
is closed under the identity, multiplication, and inversion.

Writing `hList` for the list of elements of `H` and `reps` for a list of
canonical representatives of the left cosets of `H`, the main theorem is

  `hList.length * reps.length = n`,

where `hList.length` is the order of `H`, `reps.length` is the index of `H`,
and `n` is the order of `G`.  The proof partitions `G` into the disjoint left
cosets `r * H` and counts their elements.
-/

namespace Lagrange

/-- A finite group of order `n`, presented as a group structure on `Fin n`. -/
structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c : Fin n, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Fin n, mul one a = a
  mul_one : ∀ a : Fin n, mul a one = a
  inv_mul : ∀ a : Fin n, mul (inv a) a = one
  mul_inv : ∀ a : Fin n, mul a (inv a) = one

/-- A subgroup of a finite group, represented by a Boolean membership test. -/
structure Subgroup {n : Nat} (G : FinGroup n) where
  mem : Fin n → Bool
  one_mem : mem G.one = true
  mul_mem : ∀ a b : Fin n, mem a = true → mem b = true → mem (G.mul a b) = true
  inv_mem : ∀ a : Fin n, mem a = true → mem (G.inv a) = true

variable {n : Nat} (G : FinGroup n) (H : Subgroup G)

/-- Right cancellation in a finite group. -/
theorem mul_right_cancel {a b c : Fin n} (h : G.mul a c = G.mul b c) : a = b := by
  have h' := congrArg (fun x => G.mul x (G.inv c)) h
  simpa only [G.mul_assoc, G.mul_inv, G.mul_one] using h'

/-- Left cancellation in a finite group. -/
theorem mul_left_cancel {a b c : Fin n} (h : G.mul a b = G.mul a c) : b = c := by
  have h' := congrArg (fun x => G.mul (G.inv a) x) h
  simpa only [← G.mul_assoc, G.inv_mul, G.one_mul] using h'

/-- Inversion is an involution. -/
theorem inv_inv (a : Fin n) : G.inv (G.inv a) = a := by
  apply mul_right_cancel G (c := G.inv a)
  rw [G.inv_mul, G.mul_inv]

/-- The inverse of the identity is the identity. -/
theorem inv_one : G.inv G.one = G.one := by
  apply mul_right_cancel G (c := G.one)
  rw [G.inv_mul, G.one_mul]

/-- The inverse of a product is the product of the inverses in reverse order. -/
theorem inv_mul_rev (a b : Fin n) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply mul_right_cancel G (c := G.mul a b)
  rw [G.inv_mul]
  symm
  rw [G.mul_assoc]
  rw [← G.mul_assoc (G.inv a) a b]
  rw [G.inv_mul, G.one_mul, G.inv_mul]

/-- The list of elements of the subgroup `H`. -/
def hList : List (Fin n) :=
  (List.finRange n).filter H.mem

/-- Membership in `hList` is exactly subgroup membership. -/
theorem mem_hList {a : Fin n} : a ∈ hList G H ↔ H.mem a = true := by
  unfold hList
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange a, h⟩⟩

/-- The subgroup list has no duplicate entries. -/
theorem hList_nodup : (hList G H).Nodup := by
  unfold hList
  exact List.filter_sublist.nodup (List.nodup_finRange n)

/-- The identity belongs to the subgroup list. -/
theorem one_mem_hList : G.one ∈ hList G H := by
  rw [mem_hList]
  exact H.one_mem

/-- The subgroup list is nonempty. -/
theorem hList_length_pos : 0 < (hList G H).length := by
  have := List.length_pos_iff_exists_mem.mpr ⟨G.one, one_mem_hList G H⟩
  exact this

/-- The predicate that `x` lies in the left coset `a * H`. -/
def inCoset (a x : Fin n) : Bool :=
  H.mem (G.mul (G.inv a) x)

/-- The left coset `a * H` as a filtered list of group elements. -/
def coset (a : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun x => inCoset G H a x)

/-- Membership in a left coset. -/
theorem mem_coset {a x : Fin n} : x ∈ coset G H a ↔ inCoset G H a x = true := by
  unfold coset
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange x, h⟩⟩

/-- Membership in a coset is determined by the subgroup element relating the
two base points. -/
theorem inCoset_congr {a b : Fin n} (hab : inCoset G H a b = true) (y : Fin n) :
    inCoset G H y b = inCoset G H y a := by
  apply Bool.eq_iff_iff.mpr
  unfold inCoset
  constructor
  · intro h
    have hb : b = G.mul a (G.mul (G.inv a) b) := by
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    have hmul : G.mul (G.inv y) b =
        G.mul (G.mul (G.inv y) a) (G.mul (G.inv a) b) := by
      calc
        G.mul (G.inv y) b
            = G.mul (G.inv y) (G.mul a (G.mul (G.inv a) b)) :=
                congrArg (fun z => G.mul (G.inv y) z) hb
        _ = G.mul (G.mul (G.inv y) a) (G.mul (G.inv a) b) :=
                (G.mul_assoc (G.inv y) a (G.mul (G.inv a) b)).symm
    rw [hmul] at h
    have hinv : H.mem (G.inv (G.mul (G.inv a) b)) = true :=
      H.inv_mem _ hab
    have hprod : H.mem (G.mul (G.mul (G.mul (G.inv y) a)
        (G.mul (G.inv a) b)) (G.inv (G.mul (G.inv a) b))) = true :=
      H.mul_mem _ _ h hinv
    have hcancel : G.mul (G.mul (G.mul (G.inv y) a)
        (G.mul (G.inv a) b)) (G.inv (G.mul (G.inv a) b)) =
        G.mul (G.inv y) a := by
      rw [G.mul_assoc, G.mul_inv, G.mul_one]
    rwa [hcancel] at hprod
  · intro h
    have hb : b = G.mul a (G.mul (G.inv a) b) := by
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    have hmul : G.mul (G.inv y) b =
        G.mul (G.mul (G.inv y) a) (G.mul (G.inv a) b) := by
      calc
        G.mul (G.inv y) b
            = G.mul (G.inv y) (G.mul a (G.mul (G.inv a) b)) :=
                congrArg (fun z => G.mul (G.inv y) z) hb
        _ = G.mul (G.mul (G.inv y) a) (G.mul (G.inv a) b) :=
                (G.mul_assoc (G.inv y) a (G.mul (G.inv a) b)).symm
    rw [hmul]
    exact H.mul_mem _ _ h hab

/-- The left-coset relation is symmetric. -/
theorem inCoset_symm {a b : Fin n} (h : inCoset G H a b = true) :
    inCoset G H b a = true := by
  unfold inCoset at *
  have heq : G.mul (G.inv b) a = G.inv (G.mul (G.inv a) b) := by
    rw [inv_mul_rev G, inv_inv G]
  rw [heq]
  exact H.inv_mem _ h

/-- `find?` respects pointwise-equal predicates. -/
theorem find?_congr_aux {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a, a ∈ l → p a = q a) →
      List.find? p l = List.find? q l
  | [], _ => rfl
  | a :: t, h => by
      have ha : p a = q a := h a List.mem_cons_self
      have ht : ∀ b, b ∈ t → p b = q b :=
        fun b hb => h b (List.mem_cons_of_mem a hb)
      rw [List.find?_cons, List.find?_cons, ha]
      cases q a with
      | true => rfl
      | false => exact find?_congr_aux ht

/-- A canonical representative of the left coset containing `x`: the first
element of `Fin n` whose coset contains `x`. -/
def rep (x : Fin n) : Fin n :=
  ((List.finRange n).find? (fun y => inCoset G H y x)).getD x

/-- The chosen representative really lies in the coset of `x`. -/
theorem rep_inCoset (x : Fin n) : inCoset G H (rep G H x) x = true := by
  let p : Fin n → Bool := fun y => inCoset G H y x
  have hx : p x = true := by
    unfold p inCoset
    rw [G.inv_mul]
    exact H.one_mem
  have hsome : (List.find? p (List.finRange n)).isSome = true :=
    List.find?_isSome.mpr ⟨x, List.mem_finRange x, hx⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  have hpr : p r = true := List.find?_some hr
  unfold rep
  rw [hr]
  simpa [p] using hpr

/-- The representative of an element of a coset is the same as the
representative of the coset. -/
theorem rep_eq_of_mem {a b : Fin n} (hab : inCoset G H a b = true) :
    rep G H b = rep G H a := by
  let pa : Fin n → Bool := fun y => inCoset G H y a
  let pb : Fin n → Bool := fun y => inCoset G H y b
  have hpred : ∀ y, y ∈ List.finRange n → pa y = pb y := by
    intro y _
    unfold pa pb
    exact (inCoset_congr G H hab y).symm
  have hfind : List.find? pa (List.finRange n) =
      List.find? pb (List.finRange n) :=
    find?_congr_aux hpred
  have hsome : (List.find? pb (List.finRange n)).isSome = true := by
    apply List.find?_isSome.mpr
    exact ⟨b, List.mem_finRange b, by
      unfold pb inCoset
      rw [G.inv_mul]
      exact H.one_mem⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  have hra : List.find? pa (List.finRange n) = some r := by
    rw [hfind]
    exact hr
  unfold rep
  rw [hra, hr]
  rfl

/-- Every chosen representative is a fixed point of `rep`. -/
theorem rep_fixed (x : Fin n) : rep G H (rep G H x) = rep G H x := by
  apply rep_eq_of_mem G H
  exact inCoset_symm G H (rep_inCoset G H x)

/-- The list of canonical left-coset representatives. -/
def reps : List (Fin n) :=
  (List.finRange n).filter (fun x => rep G H x == x)

/-- Membership in `reps` is exactly being a fixed point of `rep`. -/
theorem mem_reps {x : Fin n} : x ∈ reps G H ↔ rep G H x = x := by
  unfold reps
  rw [List.mem_filter, beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange x, h⟩⟩

/-- The representative list has no duplicates. -/
theorem reps_nodup : (reps G H).Nodup := by
  unfold reps
  exact List.filter_sublist.nodup (List.nodup_finRange n)

/-- The chosen representative of any element is in `reps`. -/
theorem rep_mem_reps (x : Fin n) : rep G H x ∈ reps G H := by
  rw [mem_reps]
  exact rep_fixed G H x

/-- The fiber over a representative `r`: the left coset `r * H`, listed by
multiplying every subgroup element on the left by `r`. -/
def fiber (r : Fin n) : List (Fin n) :=
  (hList G H).map (fun h => G.mul r h)

/-- Membership in a fiber is membership in the corresponding left coset. -/
theorem mem_fiber {r x : Fin n} : x ∈ fiber G H r ↔ inCoset G H r x = true := by
  unfold fiber inCoset
  rw [List.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hmem : H.mem h = true := (mem_hList G H).mp hh
    have hx : G.mul (G.inv r) (G.mul r h) = h := by
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
    rw [hx]
    exact hmem
  · intro h
    refine ⟨G.mul (G.inv r) x, ?_, ?_⟩
    · rw [mem_hList]
      exact h
    · rw [← G.mul_assoc, G.mul_inv, G.one_mul]

/-- Each fiber has the same length as the subgroup list. -/
theorem fiber_length (r : Fin n) : (fiber G H r).length = (hList G H).length := by
  unfold fiber
  rw [List.length_map]

/-- Each fiber has no duplicate entries. -/
theorem fiber_nodup (r : Fin n) : (fiber G H r).Nodup := by
  unfold fiber
  rw [List.nodup_iff_pairwise_ne]
  refine List.Pairwise.map (f := fun h => G.mul r h) ?_ (hList_nodup G H)
  intro a b hab h
  exact hab (mul_left_cancel G h)

/-- Fibers over distinct representatives are disjoint. -/
theorem fiber_disjoint {r s : Fin n} (hr : r ∈ reps G H) (hs : s ∈ reps G H)
    (hrs : r ≠ s) : ∀ x ∈ fiber G H r, ∀ y ∈ fiber G H s, x ≠ y := by
  intro x hx y hy hxy
  have hxcos : inCoset G H r x = true := (mem_fiber G H).mp hx
  have hycos : inCoset G H s y = true := (mem_fiber G H).mp hy
  subst hxy
  have hxrep : rep G H x = r := by
    have := rep_eq_of_mem G H hxcos
    rw [mem_reps] at hr
    rwa [hr] at this
  have hyrep : rep G H x = s := by
    have := rep_eq_of_mem G H hycos
    rw [mem_reps] at hs
    rwa [hs] at this
  exact hrs (hxrep.symm.trans hyrep)

/-- The concatenation of all representative fibers covers every group
element exactly once. -/
def pairs : List (Fin n) :=
  (reps G H).flatMap (fun r => fiber G H r)

/-- Membership in `pairs` is exactly membership in some representative fiber. -/
theorem mem_pairs {x : Fin n} : x ∈ pairs G H ↔
    ∃ r, r ∈ reps G H ∧ x ∈ fiber G H r := by
  unfold pairs
  rw [List.mem_flatMap]

/-- Every group element occurs in the fiber of its own representative. -/
theorem mem_pairs_of_mem_finRange (x : Fin n) : x ∈ pairs G H := by
  rw [mem_pairs]
  refine ⟨rep G H x, rep_mem_reps G H x, ?_⟩
  rw [mem_fiber]
  exact rep_inCoset G H x

/-- The concatenated fibers have no duplicate entries. -/
theorem pairs_nodup : (pairs G H).Nodup := by
  unfold pairs
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro r _
    exact fiber_nodup G H r
  · refine List.Pairwise.imp_of_mem (l := reps G H) ?_ (reps_nodup G H)
    intro r s hr hs hrs
    exact fiber_disjoint G H hr hs hrs

/-- The concatenated fibers are a permutation of the full list of group
elements. -/
theorem pairs_perm_finRange : (pairs G H).Perm (List.finRange n) := by
  rw [List.perm_ext_iff_of_nodup (pairs_nodup G H) (List.nodup_finRange n)]
  intro x
  constructor
  · intro _
    exact List.mem_finRange x
  · intro _
    exact mem_pairs_of_mem_finRange G H x

/-- The sum of a constant list is its length times the constant. -/
theorem sum_map_const {α : Type} (c : Nat) : ∀ l : List α,
    (l.map (fun _ => c)).sum = l.length * c
  | [] => by simp
  | _ :: t => by
      rw [List.map, List.sum_cons, sum_map_const c t, List.length_cons]
      rw [Nat.succ_mul]
      ac_rfl

/-- The length of `pairs` is the product of the subgroup order and the number
of coset representatives. -/
theorem pairs_length : (pairs G H).length = (hList G H).length * (reps G H).length := by
  unfold pairs
  rw [List.length_flatMap]
  have hmap : List.map (fun r => (fiber G H r).length) (reps G H) =
      List.map (fun _ => (hList G H).length) (reps G H) := by
    apply List.map_congr_left
    intro r _
    exact fiber_length G H r
  rw [hmap, sum_map_const]
  rw [Nat.mul_comm]

/-- **Lagrange's subgroup index theorem.**  The order of a subgroup times its
index equals the order of the ambient finite group. -/
theorem lagrange_theorem :
    (hList G H).length * (reps G H).length = n := by
  have hperm := pairs_perm_finRange G H
  have hlen : (pairs G H).length = n := by
    rw [hperm.length_eq, List.length_finRange]
  rw [← pairs_length G H]
  exact hlen

end Lagrange
