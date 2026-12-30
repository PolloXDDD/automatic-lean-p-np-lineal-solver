# Automatic Lean P vs NP Linear Solver

An experimental automated theorem-proving project investigating the **MUMUP conjecture**:

**SAT ∈ DTIME(2n + 10)**

Here, n denotes the total number of literal occurrences in a CNF formula. The formalization uses a fixed encoding and a deterministic multitape Turing machine.

## Search engine

The Lean 4 engine uses recursive proof search, backtracking, local hypotheses, native tactics, and indexed Mathlib lemmas.

The persistent Python controller progressively increases search depth and candidate width without a predetermined global maximum.

## Continuous research

GitHub Actions is configured to run hourly or on manual dispatch. Each search attempt has a three-minute timeout. Progress is committed to the main branch before and after each round.

- `search-progress/checkpoint.json`: round, parameters and status.
- `search-progress/latest.log`: latest search output.
- `search-progress/Proof.lean`: candidate proof if the automated checks succeed.

Persistence is currently at round level, not individual proof-tree nodes. Interrupted searches may repeat work. GitHub Actions resource limits and scheduling delays still apply.

## Repository structure

- `lean solver/MUMUP_Search_Final.lean`: formalization and proof-search engine.
- `scripts/search.py`: persistent search controller.
- `lean-toolchain` and `lakefile.toml`: Lean and Mathlib configuration.
- `.github/workflows/search.yml`: scheduled workflow.

## Current status

Three elementary proof-search tests passed without axioms in Lean Web. The MUMUP conjecture remains unproved. The initial GitHub Actions environment has not yet been independently verified.

A successful search must compile and must not depend on sorryAx. Any candidate proof requires further review of its axioms, computational model and encoding before mathematical conclusions can be drawn.

[View GitHub Actions](https://github.com/PolloXDDD/automatic-lean-p-np-lineal-solver/actions)

## Author

Kaoru Aguilera Katayama
