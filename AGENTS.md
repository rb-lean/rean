# AGENTS.md - Rean: Lean 4 $\leftrightarrow$ Redblue Plain-English Mathematical Bridge

Instructions for autonomous coding agents developing, extending, and auditing `rb-lean/rean`.

---

## 1. Core Mathematical Mandate: 100% Soundness Preservation

1. **Kernel as Anchor**: The Lean 4 kernel is the supreme source of truth. Rean must NEVER invent axioms, alter proof requirements, or assert propositions that are not verifiable in Lean 4.
2. **Zero Semantic Drift**: Every Redblue translation must faithfully reflect the quantification, typing, and hypothesis structure of the underlying Lean 4 expression.
3. **Pure Native Redblue**: All code in `rb-lean/rean` must be written in pure Redblue (`.rb`). No external C/Rust binary dependencies, no unsafe shims.

---

## 2. Directory Hierarchy

```
rean/
├── rb.toml                 # Package manifest
├── README.md               # Documentation and examples
├── AGENTS.md               # Agent guidelines
├── .coderabbit.yaml        # CodeRabbit gate
├── src/
│   ├── lib.rb              # Main module entry
│   ├── ast.rb              # Lean 4 AST node structures
│   ├── translator.rb       # Deterministic natural language synthesis
│   └── verifier.rb         # Soundness and round-trip verification
├── theorems/               # Canonical theorem definitions & exports
└── tests/                  # Verification test suite
    └── run.rb              # Master test suite runner
```

---

## 3. Mathematical Grammar & Vocabulary Standards

When translating formal symbols into Plain English:
- $\forall x : T, P(x)$ $\to$ `"for every <T> <x>, <P(x)> holds"`
- $\exists x : T, P(x)$ $\to$ `"there exists some <T> <x> such that <P(x)> holds"`
- $P \to Q$ $\to$ `"if <P> is true, then <Q> must be true"`
- $P \wedge Q$ $\to$ `"both <P> holds and <Q> holds"`
- $P \vee Q$ $\to$ `"either <P> holds or <Q> holds"`
- $\neg P$ $\to$ `"it is not the case that <P> holds"`
- $A = B$ $\to$ `"<A> is equal to <B>"`
- $A \le B$ $\to$ `"<A> is less than or equal to <B>"`
- $A \ge B$ $\to$ `"<A> is greater than or equal to <B>"`
- $x \in S$ $\to$ `"<x> is an element of <S>"`

---

## 4. Delta Testing Protocol

- Every phase or PR must run and pass the test suite:
  ```bash
  rb run tests/run.rb
  ```
- Gate execution must complete within 1–2 seconds.

---

## 5. Handling Gaps (`[BLOCKED_BY_CORE]`)

If a formal translation requires syntax or stdlib builtins not yet supported in the Redblue compiler, agents must log the issue in `docs/OUT_OF_SCOPE_FINDINGS_LEDGER.md` with status `[BLOCKED_BY_CORE]` and defer the phase upstream to `rbops`. NEVER hack the language core locally.
