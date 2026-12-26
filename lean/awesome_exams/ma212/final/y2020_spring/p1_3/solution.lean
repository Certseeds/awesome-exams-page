module

public import awesome_exams.ma212.final.y2020_spring.p1_3.statement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p1_3

public section

open MeasureTheory ProbabilityTheory

private noncomputable def unifFin3 : Measure (Fin 3) :=
  ((1 / 3 : ENNReal) • Measure.dirac 0) +
    ((1 / 3 : ENNReal) • Measure.dirac 1) +
    ((1 / 3 : ENNReal) • Measure.dirac 2)

private lemma unifFin3_prob : IsProbabilityMeasure unifFin3 := by
  constructor
  unfold unifFin3
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [show (1 / 3 : ENNReal) + 1 / 3 + 1 / 3 = (3 : ENNReal) / 3 by
    simp only [div_eq_mul_inv, one_mul]
    rw [show (3 : ENNReal) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]]
  exact ENNReal.div_self (by norm_num) (by norm_num)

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

private lemma integral_unifFin3 (f : Fin 3 → ℝ) :
    ∫ i : Fin 3, f i ∂unifFin3 = (f 0 + f 1 + f 2) / 3 := by
  unfold unifFin3
  have h0 : Integrable f ((1 / 3 : ENNReal) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h1 : Integrable f ((1 / 3 : ENNReal) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 3 : ENNReal) • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1]
  simp [integral_smul_measure, integral_dirac, smul_eq_mul]
  ring

private lemma memLp_of_finite {α : Type} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    MemLp f 2 μ := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a : α, ‖f a‖ ≤ C := by
    by_cases h : Nonempty α
    · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun a => ‖f a‖), fun a => ?_⟩
      exact Finset.le_sup' (f := fun a => ‖f a‖) (Finset.mem_univ a)
    · exact ⟨0, fun a => (h ⟨a⟩).elim⟩
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C (ae_of_all _ hC)

theorem p1_3 : p1_3_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _ X Y hX hY
    unfold Uncorrelated
    rw [covariance_eq_sub hX hY]
    exact sub_eq_zero
  · intro hA
    have : IsProbabilityMeasure unifFin3 := unifFin3_prob
    let X : Fin 3 → ℝ := ![-1, 0, 1]
    let Y : Fin 3 → ℝ := ![1, 0, 1]
    have hX : MemLp X 2 unifFin3 := memLp_of_finite unifFin3 X
    have hY : MemLp Y 2 unifFin3 := memLp_of_finite unifFin3 Y
    have hunc : Uncorrelated X Y unifFin3 := by
      unfold Uncorrelated
      rw [covariance_eq_sub hX hY, integral_unifFin3, integral_unifFin3, integral_unifFin3]
      norm_num [X, Y]
    have hind : IndepFun X Y unifFin3 := (hA (Fin 3) unifFin3 X Y hX hY).mp hunc
    have hmeas := hind.measure_inter_preimage_eq_mul (s := {0}) (t := {0})
      (measurableSet_singleton 0) (measurableSet_singleton 0)
    have hlhs : unifFin3 (X ⁻¹' {0} ∩ Y ⁻¹' {0}) = 1 / 3 := by
      have hs : X ⁻¹' {0} ∩ Y ⁻¹' {0} = {1} := by
        ext i; fin_cases i <;> simp [X, Y]
      rw [hs]; unfold unifFin3; simp
    have hx0 : unifFin3 (X ⁻¹' {0}) = 1 / 3 := by
      have hs : X ⁻¹' {0} = {1} := by ext i; fin_cases i <;> simp [X]
      rw [hs]; unfold unifFin3; simp
    have hy0 : unifFin3 (Y ⁻¹' {0}) = 1 / 3 := by
      have hs : Y ⁻¹' {0} = {1} := by ext i; fin_cases i <;> simp [Y]
      rw [hs]; unfold unifFin3; simp
    rw [hlhs, hx0, hy0] at hmeas
    have hreal := congrArg ENNReal.toReal hmeas
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at hreal
  · intro hB
    have : IsProbabilityMeasure unifBool := unifBool_prob
    let X : Bool → ℝ := fun b => if b then 1 else 0
    have hX : MemLp X 2 unifBool := memLp_of_finite unifBool X
    have hlin : (∫ b, X b + X b ∂unifBool) = (∫ b, X b ∂unifBool) + (∫ b, X b ∂unifBool) :=
      integral_add (hX.integrable one_le_two) (hX.integrable one_le_two)
    have hunc : Uncorrelated X X unifBool := (hB Bool unifBool X X hX hX).mpr hlin
    unfold Uncorrelated at hunc
    rw [covariance_eq_sub hX hX, integral_unifBool, integral_unifBool] at hunc
    norm_num [X] at hunc
  · intro hC
    have : IsProbabilityMeasure unifBool := unifBool_prob
    let μ : Measure (Bool × Bool) := unifBool.prod unifBool
    let X : Bool × Bool → ℝ := fun p => if p.1 then 2 else 0
    let Y : Bool × Bool → ℝ := fun p => if p.2 then 2 else 0
    have hX : MemLp X 2 μ := memLp_of_finite μ X
    have hY : MemLp Y 2 μ := memLp_of_finite μ Y
    have hXY : MemLp (fun p => X p * Y p) 2 μ := memLp_of_finite μ _
    have hint : ∀ f : Bool × Bool → ℝ, ∫ p, f p ∂μ =
        (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
      intro f
      unfold μ
      rw [integral_prod f (memLp_of_finite _ f |>.integrable one_le_two)]
      rw [integral_unifBool, integral_unifBool, integral_unifBool]
      ring
    have hunc : Uncorrelated X Y μ := by
      unfold Uncorrelated
      rw [covariance_eq_sub hX hY, hint, hint, hint]
      norm_num [X, Y]
    have hveq := (hC (Bool × Bool) μ X Y hX hY).mp hunc
    rw [variance_eq_integral hXY.aemeasurable, variance_eq_integral hX.aemeasurable,
      variance_eq_integral hY.aemeasurable] at hveq
    rw [hint, hint, hint, hint, hint, hint] at hveq
    norm_num [X, Y] at hveq

end

end awesome_exams.ma212.final.y2020_spring.p1_3
