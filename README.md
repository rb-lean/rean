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
│   ├── cantor.rb           # Cantor's theorem on power set cardinality
│   └── fundamental_arithmetic.rb # Unique prime factorization
└── tests/                  # Verification test suite
    ├── ast_test.rb         # Syntax tree tests
    ├── translator_test.rb  # Plain-English translation tests
    ├── verifier_test.rb    # Soundness verification tests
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

### 2. Cantor's Theorem
- **Lean 4 Source**:
  ```lean
  theorem cantor (α : Type u) : ¬ ∃ (f : α → Set α), Function.Surjective f
  ```
- **Rean Plain-English Translation**:
  > *"For any arbitrary type `alpha`, there does not exist any function `f` mapping `alpha` to sets of `alpha` such that `f` is surjective."*

### 3. Pythagorean Theorem
- **Lean 4 Source**:
  ```lean
  theorem pythagoras (a b c : Real) (h : IsRightTriangle a b c) : a^2 + b^2 = c^2
  ```
- **Rean Plain-English Translation**:
  > *"Given real numbers `a`, `b`, and `c`, if the triangle with side lengths `a`, `b`, and hypotenuse `c` forms a right triangle, then `a` squared plus `b` squared is equal to `c` squared."*

---

## Usage

### Run Test Suite
```bash
rb run tests/run.rb
```

### Translate a Theorem Expression
```redblue
import "src/lib.rb" as rean

set expr to rean.ast.forall("n", "Nat",
    rean.ast.exists("p", "Nat",
        rean.ast.and(
            rean.ast.is_prime("p"),
            rean.ast.greater_than("p", "n")
        )
    )
)

set plain to rean.translate(expr)
say plain
// Output: "for every natural number n, there exists some natural number p such that p is a prime number and p is greater than n"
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
