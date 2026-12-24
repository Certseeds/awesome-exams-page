module

public import awesome_exams.ma212.final.y2019_spring.p2_3.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2019_spring.p2_3

open MeasureTheory

public section

private lemma abs_div_le_iff {x μ se q : ℝ} (hse : 0 < se) :
    |(x - μ) / se| ≤ q ↔ x - q * se ≤ μ ∧ μ ≤ x + q * se := by
  have hse' : se ≠ 0 := ne_of_gt hse
  rw [abs_div, abs_of_pos hse, div_le_iff₀ hse, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

theorem p2_3 : p2_3_stmt := by
  intro pivot α xbar se q L U h hα hx hL
  rcases h with ⟨hpiv, hα0, hα1, hcrit, hse, hiff⟩
  rcases hcrit with ⟨hq, hcov⟩
  have hkey : ∀ μ : ℝ,
      |(xbar - μ) / se| ≤ q ↔ xbar - q * se ≤ μ ∧ μ ≤ xbar + q * se :=
    fun μ => abs_div_le_iff hse
  -- The lower endpoint is attained: L ≤ xbar - q * se.
  have hLle : L ≤ xbar - q * se := by
    have hmem : |(xbar - (xbar - q * se)) / se| ≤ q := by
      have hval : (xbar - (xbar - q * se)) / se = q := by
        field_simp [hse.ne']
        ring
      rw [hval, abs_of_pos hq]
    exact (hiff (xbar - q * se)).mp hmem |>.1
  -- The upper endpoint is attained: xbar + q * se ≤ U.
  have hUle : xbar + q * se ≤ U := by
    have hmem : |(xbar - (xbar + q * se)) / se| ≤ q := by
      have hval : (xbar - (xbar + q * se)) / se = -q := by
        field_simp [hse.ne']
        ring
      rw [hval, abs_neg, abs_of_pos hq]
    exact (hiff (xbar + q * se)).mp hmem |>.2
  have hqse : 0 ≤ q * se := mul_nonneg hq.le hse.le
  have hLU : L ≤ U := by linarith
  -- Upper endpoint is bounded above by xbar + q * se.
  have hUupper : U ≤ xbar + q * se := by
    have hR : L ≤ U ∧ U ≤ U := ⟨hLU, le_rfl⟩
    have hmem : |(xbar - U) / se| ≤ q := (hiff U).mpr hR
    exact ((hkey U).mp hmem).2
  -- Lower endpoint is bounded below by xbar - q * se.
  have hLlower : xbar - q * se ≤ L := by
    have hR : L ≤ L ∧ L ≤ U := ⟨le_rfl, hLU⟩
    have hmem : |(xbar - L) / se| ≤ q := (hiff L).mpr hR
    exact ((hkey L).mp hmem).1
  have hL_eq : L = xbar - q * se := le_antisymm hLle hLlower
  have hU_eq : U = xbar + q * se := le_antisymm hUupper hUle
  have hw : q * se = 9 - 38 / 5 := by
    have h1 : q * se = xbar - L := by rw [hL_eq]; ring
    rw [h1, hx, hL]
  rw [hU_eq, hx, hw]
  norm_num

end

end awesome_exams.ma212.final.y2019_spring.p2_3
