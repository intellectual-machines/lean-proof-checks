# Independent Lean proofs of two results from openai/math

Two theorems from OpenAI's October 2026 release of AI-written mathematics
(https://github.com/openai/math), proved in Lean 4 with Mathlib, independently of OpenAI.
At openai/math commit 231fff3d (4 December 2026) neither result has a Lean proof there.

| Folder | Paper (openai/math family) | Theorem proved | Lines |
|---|---|---|---|
| `l1-markov-cotype/` | Metric Markov cotype two of l1 (332) | Theorem 1.2: l1 has metric Markov cotype 2 with constant 12*sqrt(21) | 1,042 |
| `hypergraph-influence/` | A uniform influence bound for hypergraph properties (186) | Theorem 1.1: Var_p(f) <= C_r / (log n)^(r/(r-1)) * I_p(f) for every r-uniform hypergraph property, r >= 3 | 2,486 |

## What is checked

- Each main theorem is proved with no `sorry`; `#print axioms` shows only
  `propext`, `Classical.choice`, `Quot.sound`.
- Each project includes a standalone challenge file with the statement alone and a config for
  leanprover/comparator. Both pass: "Lean default kernel accepts the solution".
- Both projects were rebuilt from a clean clone on a second machine.

Toolchain: Lean 4 v4.34.1, Mathlib d13f23b7 (the pins openai/math uses).
To rebuild: in either folder run `lake exe cache get` and then `lake build`.

## What is not claimed

- Only the main theorem of each paper is covered. Corollaries are not.
- We do not claim that either theorem settles the open problem the paper says it settles.
  That is a question about the literature, not something Lean checks.
- The statements are our reading of the papers. Each README lists where our formal statement or
  proof route differs from the manuscript. Corrections are welcome.

## How the proofs were made

The Lean code was written by Claude (Anthropic) under the direction of Ranjeet Kumar at
Intellectual Machines. For the hypergraph theorem the intermediate statements were fixed in Lean
first and eight workers each proved one in parallel; `Influence/Main.lean` composes them.
The manuscripts are OpenAI's and are licensed CC BY 4.0 in their repository.

## Licence

Apache License 2.0 for the Lean code in this repository.

Contact: ranjeet@intellectualmachines.ai
