module

public import awesome_exams.ma212.midterm.y2025_spring.p2_7.statement
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

private lemma gaussianReal_real_Iic_eq {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (ProbabilityTheory.gaussianReal m v).real (Set.Iic x) =
      (ProbabilityTheory.gaussianReal 0 1).real
        (Set.Iic ((x - m) / Real.sqrt (v : ℝ))) := by
  let s := Real.sqrt (v : ℝ)
  have hvpos : 0 < (v : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvpos
  have hsq : s ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
  have hvNN : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) = v := by
    ext
    simp [hsq]
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ => m + z * s) =
      ProbabilityTheory.gaussianReal m v := by
    have hcompose : (fun z : ℝ => m + z * s) =
        (fun w : ℝ => m + w) ∘ (fun z : ℝ => z * s) := rfl
    rw [hcompose, ← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [ProbabilityTheory.gaussianReal_map_mul_const,
      ProbabilityTheory.gaussianReal_map_const_add]
    have hmean : s * 0 + m = m := by ring
    have hvar : (NNReal.mk (s ^ 2) (sq_nonneg s)) * 1 = v := by
      rw [mul_one]
      ext
      simp [hsq]
    rw [hmean, hvar]
  have hmapReal := map_measureReal_apply (μ := ProbabilityTheory.gaussianReal 0 1)
    (f := fun z : ℝ => m + z * s) (s := Set.Iic x) (by fun_prop) measurableSet_Iic
  rw [hmap] at hmapReal
  rw [hmapReal]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_Iic]
  constructor
  · intro hz
    rw [le_div_iff₀ hs_pos]
    linarith
  · intro hz
    have hz' : z * s ≤ x - m := (le_div_iff₀ hs_pos).mp hz
    linarith

private lemma Phi27_symm : Phi27 (-1) = 1 - Phi27 1 := by
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  haveI : NullSingletonClass μ0 :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  change μ0.real (Set.Iic (-1 : ℝ)) = 1 - μ0.real (Set.Iic (1 : ℝ))
  have hmap : μ0.map (fun x : ℝ => -x) = μ0 := by
    simpa [μ0] using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have h1 : μ0.real (Set.Iic (-1 : ℝ)) = μ0.real (Set.Ici (1 : ℝ)) := by
    calc μ0.real (Set.Iic (-1 : ℝ))
        = (μ0.map (fun x : ℝ => -x)).real (Set.Iic (-1 : ℝ)) := by rw [hmap]
      _ = μ0.real ((fun x : ℝ => -x) ⁻¹' Set.Iic (-1 : ℝ)) :=
          map_measureReal_apply (by fun_prop) measurableSet_Iic
      _ = μ0.real (Set.Ici (1 : ℝ)) := by
          congr 1
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
          constructor <;> intro h <;> linarith
  have h2 : μ0.real (Set.Ici (1 : ℝ)) = 1 - μ0.real (Set.Iio (1 : ℝ)) := by
    have h := measureReal_compl (μ := μ0) (s := Set.Iio (1 : ℝ)) measurableSet_Iio
    have hcompl : (Set.Iio (1 : ℝ))ᶜ = Set.Ici (1 : ℝ) := by
      ext x
      simp
    rw [hcompl, probReal_univ] at h
    exact h
  have h3 : μ0.real (Set.Iio (1 : ℝ)) = μ0.real (Set.Iic (1 : ℝ)) :=
    measureReal_congr (Iio_ae_eq_Iic (a := (1 : ℝ)))
  rw [h1, h2, h3]

private lemma Phi27_strictMono : StrictMono Phi27 := by
  intro x y hxy
  unfold Phi27
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  change μ0.real (Set.Iic x) < μ0.real (Set.Iic y)
  have hdecomp : μ0.real (Set.Iic y) =
      μ0.real (Set.Iic x) + μ0.real (Set.Ioc x y) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hxy.le]
    exact measureReal_union (μ := μ0)
      (by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact not_lt_of_ge hz1 hz2.1)
      measurableSet_Ioc
  have hpos : 0 < μ0.real (Set.Ioc x y) := by
    have hvol : volume (Set.Ioc x y) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hxy)
    have hAC : volume ≪ μ0 := by
      simpa [μ0] using ProbabilityTheory.gaussianReal_absolutelyContinuous' (μ := 0) (v := 1)
        (by norm_num : (1 : ℝ≥0) ≠ 0)
    have hne : μ0 (Set.Ioc x y) ≠ 0 := by
      intro h0
      exact hvol (hAC h0)
    have hneR : μ0.real (Set.Ioc x y) ≠ 0 := by
      rwa [measureReal_ne_zero_iff]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hneR)
  linarith

theorem p2_7 : p2_7_stmt := by
  have hprob : ∀ μ : ℝ, IsProbabilityMeasure (normal27 μ) := by
    intro μ
    unfold normal27
    infer_instance
  have hstd : ∀ μ : ℝ, (normal27 μ).real (Set.Iic (1 : ℝ)) =
      Phi27 ((1 - μ) / 2) := by
    intro μ
    unfold normal27 Phi27
    have h := gaussianReal_real_Iic_eq (m := μ) (v := (4 : ℝ≥0)) (by norm_num) (1 : ℝ)
    have hsqrt : Real.sqrt (((4 : ℝ≥0) : ℝ)) = 2 := by
      have hcast : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
      rw [hcast, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h] at *
    rw [hsqrt]
  refine ⟨hprob, hstd, ?_, ?_⟩
  · exact Phi27_symm
  · intro hPhi1 μ hP
    rw [hstd μ] at hP
    have heq : Phi27 ((1 - μ) / 2) = Phi27 (-1) := by
      rw [hP, Phi27_symm, hPhi1]
      norm_num
    have harg := Phi27_strictMono.injective heq
    linarith

end

end awesome_exams.ma212.midterm.y2025_spring.p2_7
