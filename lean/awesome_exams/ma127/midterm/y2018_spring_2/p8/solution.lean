module

public import awesome_exams.ma127.midterm.y2018_spring_2.p8.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p8

open Filter
open scoped Topology

@[expose] public section

private lemma seq8_pos (n : ℕ) : 0 < seq8 n := by
  induction n with
  | zero => norm_num [seq8]
  | succ n ih =>
      change 0 < seq8 n / 2 + 1 / seq8 n
      positivity

private lemma seq8_ge_sqrt2 (n : ℕ) : Real.sqrt 2 ≤ seq8 (n + 1) := by
  have hpos : 0 < seq8 n := seq8_pos n
  change Real.sqrt 2 ≤ seq8 n / 2 + 1 / seq8 n
  have hsq : (seq8 n / 2 + 1 / seq8 n) ^ 2 =
      2 + (seq8 n / 2 - 1 / seq8 n) ^ 2 := by
    field_simp [hpos.ne']
    ring
  have h2le : (2 : ℝ) ≤ (seq8 n / 2 + 1 / seq8 n) ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (seq8 n / 2 - 1 / seq8 n)]
  have hnonneg : 0 ≤ seq8 n / 2 + 1 / seq8 n := by positivity
  calc
    Real.sqrt 2 ≤ Real.sqrt ((seq8 n / 2 + 1 / seq8 n) ^ 2) :=
      Real.sqrt_le_sqrt h2le
    _ = seq8 n / 2 + 1 / seq8 n := Real.sqrt_sq hnonneg

private lemma seq8_step_le (n : ℕ) : seq8 (n + 2) ≤ seq8 (n + 1) := by
  have hge : Real.sqrt 2 ≤ seq8 (n + 1) := seq8_ge_sqrt2 n
  have hpos : 0 < seq8 (n + 1) := seq8_pos (n + 1)
  change seq8 (n + 1) / 2 + 1 / seq8 (n + 1) ≤ seq8 (n + 1)
  have hsq : (2 : ℝ) ≤ (seq8 (n + 1)) ^ 2 := by
    have h1 : (Real.sqrt 2) ^ 2 ≤ (seq8 (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 2) hge 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have hinv : 1 / seq8 (n + 1) ≤ seq8 (n + 1) / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hsq]
  linarith

private noncomputable def tail8 (n : ℕ) : ℝ := seq8 (n + 1)

private lemma tail8_antitone : Antitone tail8 := by
  apply antitone_nat_of_succ_le
  intro n
  change seq8 (n + 2) ≤ seq8 (n + 1)
  exact seq8_step_le n

private lemma tail8_bddBelow : BddBelow (Set.range tail8) := by
  refine ⟨Real.sqrt 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact seq8_ge_sqrt2 n

theorem p8 : p8_stmt := by
  unfold p8_stmt
  let L : ℝ := ⨅ n, tail8 n
  have hT : Tendsto tail8 atTop (𝓝 L) := by
    exact tendsto_atTop_ciInf tail8_antitone tail8_bddBelow
  have hT' : Tendsto (fun n : ℕ => seq8 (n + 1)) atTop (𝓝 L) := by
    change Tendsto tail8 atTop (𝓝 L)
    exact hT
  have hS : Tendsto seq8 atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mp hT'
  have hL_ge : Real.sqrt 2 ≤ L := by
    apply ge_of_tendsto' hT
    intro n
    exact seq8_ge_sqrt2 n
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hL_ge
  have hRhs : Tendsto (fun n : ℕ => seq8 n / 2 + 1 / seq8 n) atTop
      (𝓝 (L / 2 + 1 / L)) := by
    have h1 : Tendsto (fun n : ℕ => seq8 n / 2) atTop (𝓝 (L / 2)) :=
      hS.div_const 2
    have h2 : Tendsto (fun n : ℕ => 1 / seq8 n) atTop (𝓝 (1 / L)) := by
      have hinv : Tendsto (fun n : ℕ => (seq8 n)⁻¹) atTop (𝓝 L⁻¹) :=
        hS.inv₀ hL_pos.ne'
      simpa [one_div] using hinv
    exact h1.add h2
  have hRhs' : Tendsto (fun n : ℕ => seq8 (n + 1)) atTop (𝓝 (L / 2 + 1 / L)) := by
    have hfun : (fun n : ℕ => seq8 n / 2 + 1 / seq8 n) =
        fun n : ℕ => seq8 (n + 1) := by
      funext n
      rfl
    rwa [hfun] at hRhs
  have hL_eq : L = L / 2 + 1 / L := tendsto_nhds_unique hT' hRhs'
  have hL_sq : L ^ 2 = 2 := by
    have hne : L ≠ 0 := hL_pos.ne'
    have h1 : L / 2 = 1 / L := by linarith [hL_eq]
    field_simp [hne] at h1
    linarith [h1]
  have hL_sqrt : L = Real.sqrt 2 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hL_pos)]
    exact hL_sq.symm
  simpa [hL_sqrt] using hS

end

end awesome_exams.ma127.midterm.y2018_spring_2.p8
