module

public import awesome_exams.ma212.final.y2022_spring.p1_3.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p1_3

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

public section

private noncomputable def unifBool : Measure Bool :=
  ((1 / 2 : ENNReal) • Measure.dirac true) + ((1 / 2 : ENNReal) • Measure.dirac false)

private lemma unifBool_prob : IsProbabilityMeasure unifBool := by
  constructor
  unfold unifBool
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma integral_unifBool (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂unifBool = (f true + f false) / 2 := by
  unfold unifBool
  have hlt : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure hlt)
    ((integrable_dirac (by simp)).smul_measure hlt)]
  simp [integral_smul_measure, integral_dirac, smul_eq_mul]
  ring

private lemma memLp_unifBool (f : Bool → ℝ) : MemLp f 2 unifBool := by
  have : IsProbabilityMeasure unifBool := unifBool_prob
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (max ‖f true‖ ‖f false‖) (ae_of_all _ fun b => by cases b <;> simp)

theorem p1_3 : p1_3_stmt := by
  have : IsProbabilityMeasure unifBool := unifBool_prob
  let X : Bool → ℝ := fun b => if b then 1 else -1
  have hX : MemLp X 2 unifBool := memLp_unifBool X
  have hvarX : variance X unifBool = 1 := by
    rw [variance_eq_integral hX.aemeasurable, integral_unifBool, integral_unifBool]
    norm_num [X]
  have hposX : 0 < variance X unifBool := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ X Y hX hY hvar hv
    unfold corrCoeff
    have hvne : variance X P ≠ 0 := ne_of_gt hv
    have hsqrt : Real.sqrt (variance X P * variance Y P) = variance X P := by
      rw [← hvar, ← sq, Real.sqrt_sq (le_of_lt hv)]
    rw [hsqrt]
    have hcorr : covariance X Y P / variance X P = 1 ↔ covariance X Y P = variance X P := by
      constructor
      · intro h
        field_simp [hvne] at h
        linarith
      · intro h
        rw [h, div_self hvne]
    rw [hcorr]
    have hcov : cov[fun ω => X ω - Y ω, X; P] = variance X P - covariance X Y P := by
      rw [covariance_fun_sub_left hX hY hX, covariance_self hX.aemeasurable]
      simp [covariance_comm]
    rw [hcov]
    constructor <;> intro h <;> linarith
  · intro hA
    have hiff := hA Bool unifBool X X hX hX rfl hposX
    have hcorr1 : corrCoeff unifBool X X = 1 := by
      unfold corrCoeff
      rw [covariance_self hX.aemeasurable, hvarX]
      norm_num
    have hcov0 := hiff.mp hcorr1
    rw [covariance_eq_sub (memLp_unifBool _) hX, integral_unifBool, integral_unifBool,
      integral_unifBool] at hcov0
    norm_num [X] at hcov0
  · intro hB
    have hiff := hB Bool unifBool X X hX hX rfl hposX
    have hcorr1 : corrCoeff unifBool X X = 1 := by
      unfold corrCoeff
      rw [covariance_self hX.aemeasurable, hvarX]
      norm_num
    have hcov0 := hiff.mp hcorr1
    rw [covariance_eq_sub (memLp_unifBool _) hX, integral_unifBool, integral_unifBool,
      integral_unifBool] at hcov0
    norm_num [X] at hcov0
  · intro hC
    let Y : Bool → ℝ := fun b => -X b
    have hY : MemLp Y 2 unifBool := memLp_unifBool Y
    have hvarY : variance Y unifBool = variance X unifBool := by
      rw [variance_eq_integral hY.aemeasurable, variance_eq_integral hX.aemeasurable]
      rw [integral_unifBool, integral_unifBool, integral_unifBool, integral_unifBool]
      norm_num [X, Y]
    have hiff := hC Bool unifBool X Y hX hY hvarY.symm hposX
    have hcov0 : cov[fun b => X b + Y b, fun b => X b - Y b; unifBool] = 0 := by
      rw [covariance_eq_sub (memLp_unifBool _) (memLp_unifBool _),
        integral_unifBool, integral_unifBool, integral_unifBool]
      norm_num [X, Y]
    have hcorr1 := hiff.mpr hcov0
    unfold corrCoeff at hcorr1
    rw [covariance_eq_sub hX hY, integral_unifBool, integral_unifBool, integral_unifBool,
      hvarY, hvarX] at hcorr1
    norm_num [X, Y] at hcorr1

end

end awesome_exams.ma212.final.y2022_spring.p1_3
