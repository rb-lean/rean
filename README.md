# Rean: Lean 4 $\leftrightarrow$ Redblue Plain-English Mathematical Bridge

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4 Version](https://img.shields.io/badge/Lean-4.15.0-purple.svg)](https://leanprover.github.io/)
[![Redblue VM](https://img.shields.io/badge/Redblue-Pure%20Native-crimson.svg)](https://github.com/authorss81/redblue)
[![Orchestrator](https://img.shields.io/badge/Ops-rb--lean%2Frean--ops-brightgreen.svg)](https://github.com/rb-lean/rean-ops)

**Rean** is the formal mathematical bridge between the [Lean 4](https://leanprover.github.io/) interactive theorem prover and the **Redblue** programming language.

It allows mathematicians, educators, researchers, and non-technical auditors to read formal Lean 4 theorem statements and goal-state deductions in **unambiguous, natural Plain English**, while preserving **100% mathematical soundness** by anchoring truth in Lean 4's verified kernel.

---

## The Core Philosophy: Sound Formal Math in Plain English

Formal proof assistants like Lean 4, Coq, and Isabelle guarantee absolute mathematical soundness, but their syntax ($\forall, \exists, \lambda, \Pi, \vdash, \hookrightarrow$) presents a steep barrier to the wider mathematical community.

Redblue is designed to be as readable as plain English (`if count is greater than 10 then say "Hello"`). **Rean bridges these worlds**:

```
 ┌─────────────────────────┐               ┌───────────────────────────┐               ┌───────────────────────────┐
 │   Lean 4 Formal Proof   │  InfoTree /   │   Rean Translation Engine │  Deterministic│  Redblue Plain-English    │
 │   Kernel & Mathlib4     │ ────────────> │  (AST Soundness Auditor)  │ ────────────> │   Mathematical Prose      │
 │  theorem infinitude_of_ │   AST Export  │   - Expression parsing    │  Translation  │ "For every natural number │
 │  primes : ...           │               │   - Proof-tree deduction  │               │  n, there exists a prime  │
 └─────────────────────────┘               └───────────────────────────┘               │  number p greater than n" │
                                                                                       └───────────────────────────┘
```

1. **Kernel Truth as Anchor**: Lean 4's verified kernel remains the single source of truth. Rean does not replace formal verification; it exposes it.
2. **Deterministic Translation**: Every formal construct (propositions, dependent function types, inductive constructors, tactic deduction steps) maps to a deterministic English phrasing.
3. **Auditable Goal States**: At every step of an interactive tactic proof, Rean translates intermediate goal hypotheses and deduction targets into plain prose, allowing intuitive proof comprehension.

---

## Directory Structure

```
rean/
├── rb.toml                 # Package manifest
├── redblue.manifest        # Redblue project manifest
├── README.md               # Architecture and documentation
├── AGENTS.md               # Standing technical standards for autonomous contributors
├── .coderabbit.yaml        # AI-assisted code review gate
├── src/
│   ├── lib.rb              # Main library interface & CLI dispatch
│   ├── ast.rb              # Lean 4 AST & InfoTree data models
│   ├── translator.rb       # Deterministic AST -> Plain-English converter
│   └── verifier.rb         # Mathematical soundness auditor
├── theorems/               # Canonical formalized theorems & translations
│   ├── euclid_primes.rb    # Infinitude of prime numbers
│   ├── pythagoras.rb       # Pythagorean theorem in Euclidean geometry
│   ├── sqrt2_irrational.rb # Irrationality of the square root of 2
│   └── pigeonhole.rb       # Finite pigeonhole principle
├── modules/                # Importable Redblue module mirrors
│   ├── Rean.rb
│   ├── EuclidPrimes.rb
│   ├── Pythagoras.rb
│   ├── Sqrt2Irrational.rb
│   └── Pigeonhole.rb
└── tests/                  # Verification test suite
    ├── ast_test.rb         # Syntax tree tests
    ├── translator_test.rb  # Plain-English translation tests
    ├── verifier_test.rb    # Soundness verification tests
    ├── sqrt2_irrational_test.rb # sqrt(2) theorem component tests
    ├── pigeonhole_test.rb  # Pigeonhole theorem & AST roundtrip tests
    └── run.rb              # Master test runner
```

---

## Canonical Examples

### 1. Euclid's Theorem on the Infinitude of Primes
- **Lean 4 Source**:
  ```lean
  theorem infinitude_of_primes (n : Nat) : ∃ p, Nat.Prime p ∧ p > n
  ```
- **Rean Plain-English Translation**:
  > *"For every natural number `n`, there exists some natural number `p` such that `p` is a prime number and `p` is greater than `n`."*

### 2. Irrationality of the Square Root of 2
- **Lean 4 / Mathlib Source**:
  ```lean
  theorem irrational_sqrt_two : Irrational (Real.sqrt 2) := by
    simpa using Nat.prime_two.irrational_sqrt
  ```
- **Rean Plain-English Translation**:
  > *"Theorem 'irrational_sqrt_two': Real.sqrt 2 is an irrational number"*

### 3. Pythagorean Theorem
- **Lean 4 Source**:
  ```lean
  theorem pythagoras (a b c : Real) (h : IsRightTriangle a b c) : a^2 + b^2 = c^2
  ```
- **Rean Plain-English Translation**:
  > *"Given real numbers `a`, `b`, and `c`, if the triangle with side lengths `a`, `b`, and hypotenuse `c` forms a right triangle, then `a` squared plus `b` squared is equal to `c` squared."*

### 4. Finite Pigeonhole Principle
- **Lean 4 / Mathlib Source**:
  ```lean
  theorem pigeonhole (n : Nat) (f : Fin (n + 1) -> Fin n) :
      exists a b : Fin (n + 1), a != b and f a = f b
  ```
- **Rean Plain-English Translation**:
  > *"Theorem 'pigeonhole': for every natural number `n`, for every assignment from `n + 1` pigeons to `n` holes `f`, there exists some pigeon index `a` such that there exists some pigeon index `b` such that both it is not the case that `a` is equal to `b` and `f` applied to `a` is equal to `f` applied to `b` holds"*

---

## Usage

### Run Test Suite
```bash
rb run tests/run.rb
```

### Translate a Theorem Expression
```redblue
import Rean as rean

set p to rean.make_var("p")
set n to rean.make_var("n")
set prime_p to rean.make_predicate("Prime", "p")
set p_gt_n to rean.make_greater_than(p, n)
set body to rean.make_and(prime_p, p_gt_n)
set exists_p to rean.make_exists("p", "Nat", body)
set forall_n to rean.make_forall("n", "Nat", exists_p)

set plain to rean.translate(forall_n)
say plain
// Output: "for every natural number n, there exists some natural number p such that both p is a prime number and p is greater than n holds"
```

---

## Autonomous Operations (`rb-lean/rean-ops`)

Development of Rean is orchestrated by [`rb-lean/rean-ops`](https://github.com/rb-lean/rean-ops):
- **5-Way Parallel Concurrency**: Up to 5 parallel AI workers per queue (capped at 18 runners max per org).
- **Delta Verification Gates**: Every change executes single-target theorem verification in under 2 seconds.
- **Mathlib4 Integration**: Nightly sweeps verify syntactic and semantic coverage against upstream Lean 4 Mathlib benchmarks.

---

## License
MIT License. Copyright (c) 2026 authorss81 and Redblue Formal Math Contributors.
