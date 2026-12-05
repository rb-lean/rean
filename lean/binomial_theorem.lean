import Init

/-!
# Binomial Expansion Identity

Kernel-checked Lean 4 formalization of the binomial theorem.  The theorem
`binomial_theorem` proves, for all natural numbers `a`, `b`, and `n`,

  (a + b)^n = sum_{k=0}^{n} choose n k * a^k * b^(n-k).

The coefficient recurrence and the finite sum are defined locally so the
development is self-contained and depends only on Lean's `Init` module.
This is the arithmetic core of the real-valued statement translated by Rean.
-/

set_option linter.unusedVariables false

/-- Binomial coefficient defined by Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

def choosePrev (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => choose n k

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

def shiftFun (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => g k

def bsum (a b n : Nat) : Nat :=
  sumTo (fun k => choose n k * a ^ k * b ^ (n - k)) (n+1)

theorem sumTo_succ (f : Nat → Nat) (n : Nat) :
    sumTo f (n+1) = sumTo f n + f n := rfl

theorem choose_succ_eq (n k : Nat) :
    choose (n+1) k = choose n k + choosePrev n k := by
  cases k with
  | zero => cases n <;> simp [choose, choosePrev]
  | succ k =>
      cases n with
      | zero => simp [choose, choosePrev]
      | succ n =>
          simp only [choose, choosePrev]
          ac_rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, k+1, h => by simp [choose]
  | n+1, 0, h => by omega
  | n+1, k+1, h => by
      simp only [choose]
      have h1 : n < k := by omega
      have h2 : n < k + 1 := by omega
      rw [choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2, Nat.add_zero]

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun k => f k + g k) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
      simp only [sumTo, ih]
      ac_rfl

theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumTo (fun k => c * f k) n = c * sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
      simp only [sumTo, ih, Nat.mul_add]

theorem sumTo_ext (f g : Nat → Nat) (n : Nat) (h : ∀ k, f k = g k) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, h n]

theorem sumTo_ext_range (f g : Nat → Nat) (n : Nat) (h : ∀ k, k < n → f k = g k) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumTo]
      rw [ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))]
      rw [h n (Nat.lt_succ_self n)]

theorem sumTo_shift (g : Nat → Nat) (n : Nat) :
    sumTo (shiftFun g) (n+1) = sumTo g n := by
  induction n with
  | zero => simp [sumTo, shiftFun]
  | succ n ih =>
      rw [sumTo_succ, ih, sumTo_succ]
      simp only [shiftFun]

theorem bsum_zero (a b : Nat) : bsum a b 0 = 1 := by
  simp [bsum, sumTo, choose]

theorem bsum_succ (a b n : Nat) : bsum a b (n+1) = (a+b) * bsum a b n := by
  unfold bsum
  have hchoose : ∀ k, choose (n+1) k * a ^ k * b ^ (n+1 - k)
      = (choose n k * a ^ k * b ^ (n+1 - k))
        + (choosePrev n k * a ^ k * b ^ (n+1 - k)) := by
    intro k
    rw [choose_succ_eq]
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [sumTo_ext _ _ _ hchoose]
  rw [sumTo_add]
  have hS1 : sumTo (fun k => choose n k * a ^ k * b ^ (n+1 - k)) (n+2)
      = b * sumTo (fun k => choose n k * a ^ k * b ^ (n - k)) (n+1) := by
    rw [sumTo_succ]
    have hzero : choose n (n+1) * a ^ (n+1) * b ^ (n+1 - (n+1)) = 0 := by
      rw [choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    rw [hzero, Nat.add_zero]
    rw [← sumTo_mul_left b (fun k => choose n k * a ^ k * b ^ (n-k)) (n+1)]
    apply sumTo_ext_range
    intro k hk
    have hexp : n + 1 - k = (n - k) + 1 := by omega
    rw [hexp, Nat.pow_succ]
    ac_rfl
  have hS2 : sumTo (fun k => choosePrev n k * a ^ k * b ^ (n+1 - k)) (n+2)
      = a * sumTo (fun k => choose n k * a ^ k * b ^ (n - k)) (n+1) := by
    have hshift : (fun k => choosePrev n k * a ^ k * b ^ (n+1 - k))
        = shiftFun (fun j => choose n j * a ^ (j+1) * b ^ (n-j)) := by
      funext k
      cases k with
      | zero => simp [choosePrev, shiftFun]
      | succ k => simp [choosePrev, shiftFun]
    rw [hshift, sumTo_shift]
    rw [← sumTo_mul_left a (fun j => choose n j * a ^ j * b ^ (n-j)) (n+1)]
    apply sumTo_ext_range
    intro j hj
    rw [Nat.pow_succ]
    ac_rfl
  rw [hS1, hS2, Nat.add_mul]
  ac_rfl

/-- The binomial expansion identity, proved by induction using Pascal's rule. -/
theorem binomial_theorem (a b n : Nat) :
    (a + b) ^ n =
      sumTo (fun k => choose n k * a ^ k * b ^ (n - k)) (n+1) := by
  induction n with
  | zero => simp [sumTo, choose, Nat.pow_zero]
  | succ n ih =>
      rw [Nat.pow_succ, ih]
      change bsum a b n * (a+b) = bsum a b (n+1)
      rw [bsum_succ]
      ac_rfl
