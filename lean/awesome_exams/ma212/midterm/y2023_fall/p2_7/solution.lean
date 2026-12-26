module

public import awesome_exams.ma212.midterm.y2023_fall.p2_7.statement
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_7

open MeasureTheory
open scoped NNReal

@[expose] public section

private lemma standard_strictMono :
    StrictMono (fun x : ℝ => (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)) := by
  intro x y hxy
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  have hdecomp : μ0.real (Set.Iic y) =
      μ0.real (Set.Iic x) + μ0.real (Set.Ioc x y) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hxy.le]
    exact measureReal_union (μ := μ0)
      (by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact not_lt_of_ge hz1 hz2.1)
      measurableSet_Ioc (measure_ne_top μ0 _) (measure_ne_top μ0 _)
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

private lemma standard_real_Ici (z : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici z) =
      1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic z) := by
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  haveI : NullSingletonClass μ0 :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have h := measureReal_compl (μ := μ0) (s := Set.Iio z) measurableSet_Iio
  have hcompl : (Set.Iio z)ᶜ = Set.Ici z := by ext x; simp
  rw [hcompl, probReal_univ] at h
  have hIio : μ0.real (Set.Iio z) = μ0.real (Set.Iic z) :=
    measureReal_congr (Iio_ae_eq_Iic (a := z))
  linarith

private lemma gaussianReal_real_Ici_eq {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (ProbabilityTheory.gaussianReal m v).real (Set.Ici x) =
      1 - (ProbabilityTheory.gaussianReal 0 1).real
        (Set.Iic ((x - m) / Real.sqrt (v : ℝ))) := by
  let s := Real.sqrt (v : ℝ)
  have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg v) (Ne.symm (by
    intro h
    exact hv (NNReal.coe_injective h)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvpos
  have hsq : s ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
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
    (f := fun z : ℝ => m + z * s) (s := Set.Ici x) (by fun_prop) measurableSet_Ici
  rw [hmap] at hmapReal
  rw [hmapReal]
  have hpre : (fun z : ℝ => m + z * s) ⁻¹' Set.Ici x = Set.Ici ((x - m) / s) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici]
    constructor
    · intro hz
      rw [div_le_iff₀ hs_pos]
      linarith
    · intro hz
      have hz' : (x - m) ≤ z * s := (div_le_iff₀ hs_pos).mp hz
      linarith
  rw [hpre]
  change (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici ((x - m) / s)) =
    1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic ((x - m) / s))
  exact standard_real_Ici ((x - m) / s)

theorem p2_7 : p2_7_stmt := by
  intro a ha
  have hsqA_nonneg : (0 : ℝ) ≤ a ^ 2 := sq_nonneg a
  have hvA : Real.toNNReal (a ^ 2) ≠ 0 := by
    intro h
    have hco : (Real.toNNReal (a ^ 2) : ℝ) = a ^ 2 := Real.coe_toNNReal _ hsqA_nonneg
    have hpos : (0 : ℝ) < (Real.toNNReal (a ^ 2) : ℝ) := by
      rw [hco]
      positivity
    rw [h] at hpos
    simp at hpos
  have hvB : (100 : ℝ≥0) ≠ 0 := by norm_num
  have hsqrtA : Real.sqrt ((Real.toNNReal (a ^ 2) : ℝ≥0) : ℝ) = a := by
    rw [Real.coe_toNNReal _ hsqA_nonneg, Real.sqrt_sq ha.le]
  have hsqrtB : Real.sqrt (((100 : ℝ≥0) : ℝ)) = 10 := by
    have hcast : ((100 : ℝ≥0) : ℝ) = 100 := by norm_num
    rw [hcast, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hPA : (scoreA27 a).real (Set.Ici (60 : ℝ)) =
      1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-5 / a)) := by
    unfold scoreA27
    rw [gaussianReal_real_Ici_eq hvA 60, hsqrtA]
    have harg : (60 - (65 : ℝ)) / a = -5 / a := by ring
    rw [harg]
  have hPB : (scoreB27 a).real (Set.Ici (60 : ℝ)) =
      1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-a / 10)) := by
    unfold scoreB27
    rw [gaussianReal_real_Ici_eq hvB 60, hsqrtB]
    have harg : (60 - (60 + a)) / 10 = -a / 10 := by ring
    rw [harg]
  rw [hPA, hPB]
  have h1 : (1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-5 / a)) ≥
      1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-a / 10))) ↔
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-5 / a)) ≤
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-a / 10)) := by
    constructor <;> intro h <;> linarith
  rw [h1, standard_strictMono.le_iff_le]
  have hstep1 : -5 / a ≤ -a / 10 ↔ a ^ 2 ≤ 50 := by
    rw [div_le_iff₀ ha]
    constructor <;> intro h <;> nlinarith
  rw [hstep1]
  have hstep2 : a ^ 2 ≤ 50 ↔ a ≤ 5 * Real.sqrt 2 := by
    have hb : (0 : ℝ) ≤ 5 * Real.sqrt 2 := by positivity
    have hb2 : (5 * Real.sqrt 2) ^ 2 = 50 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← hb2]
    exact sq_le_sq₀ ha.le hb
  exact hstep2

end

end awesome_exams.ma212.midterm.y2023_fall.p2_7
