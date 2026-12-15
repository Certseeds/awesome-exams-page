module

public import Mathlib

-- The Lean code follows this repository's license; disable Mathlib's per-file copyright-header
-- linter instead of inventing a per-file copyright header.
set_option linter.style.header false

/-!
# `awesome_exams.basic`

Smoke-test module for the Lean project: imports Mathlib and checks that `omega` is available.
-/

public section

/-- Smoke test: Mathlib and the `omega` tactic are available in this project. -/
theorem add_comm_smoke (a b : ℕ) : a + b = b + a := by
  omega
