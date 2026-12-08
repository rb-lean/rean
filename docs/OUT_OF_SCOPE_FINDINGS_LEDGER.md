# Out-of-Scope Findings & Upstream Core Blockers Ledger

Entries logged here follow `AGENTS.md` Section "Out-of-Scope Findings & Defect Protocol"
and `docs/FUTURE_ROADMAP_AND_DEFERRED.md` Section 31.1 (`[BLOCKED_BY_CORE]` / `[COMPILER_REGRESSION]`).

| ID | Status | Target Component | Summary | Reproduction Snippet | Upstream Link |
|---|---|---|---|---|---|
| CRT-001 | [BLOCKED_BY_CORE] | ChineseRemainderTheorem (rean-036) | Witness and remainder expressions are stored as opaque `var`/`const` names because the shared AST has no structured `add`, `sub`, or `mod` expression nodes. Examples: `a * n * v + b * m * u`, `(a * n * v + b * m * u) % (m * n)`, `x % (m * n)`. Validation therefore preserves these as text rather than checking their arithmetic structure. | `ChineseRemainderTheorem.get_witness().right` is `{ kind: "var", name: "a * n * v + b * m * u" }`; `get_reduced_witness().right` is `{ kind: "const", name: "(a * n * v + b * m * u) % (m * n)" }` | rbops |
