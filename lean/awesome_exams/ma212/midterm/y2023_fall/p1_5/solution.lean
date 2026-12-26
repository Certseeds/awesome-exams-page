module

public import awesome_exams.ma212.midterm.y2023_fall.p1_5.statement
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

private lemma standard_Iic_zero :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
  let μ0 := ProbabilityTheory.gaussianReal 0 1
  haveI : NullSingletonClass μ0 :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hmap : μ0.map (fun x : ℝ => -x) = μ0 := by
    simpa [μ0] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : μ0.real (Set.Iic (0 : ℝ)) = μ0.real (Set.Ioi (0 : ℝ)) := by
    calc μ0.real (Set.Iic (0 : ℝ))
        = (μ0.map (fun x : ℝ => -x)).real (Set.Iic (0 : ℝ)) := by rw [hmap]
      _ = μ0.real ((fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ)) :=
          map_measureReal_apply (by fun_prop) measurableSet_Iic
      _ = μ0.real (Set.Ici (0 : ℝ)) := by
          congr 1
          ext x
          simp
      _ = μ0.real (Set.Ioi (0 : ℝ)) :=
          measureReal_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm
  have h2 : μ0.real (Set.Ioi (0 : ℝ)) = 1 - μ0.real (Set.Iic (0 : ℝ)) := by
    have h := measureReal_compl (μ := μ0) (s := Set.Iic (0 : ℝ)) measurableSet_Iic
    have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := by
      ext x; simp
    rw [hcompl, probReal_univ] at h
    exact h
  linarith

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

private lemma gaussianReal_real_Iic_eq {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (ProbabilityTheory.gaussianReal m v).real (Set.Iic x) =
      (ProbabilityTheory.gaussianReal 0 1).real
        (Set.Iic ((x - m) / Real.sqrt (v : ℝ))) := by
  let s := Real.sqrt (v : ℝ)
  have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg v) (Ne.symm (by
    intro h
    exact hv (NNReal.coe_injective h)))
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

private lemma probReal_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) {p : ℝ → Prop}
    (hp : MeasurableSet {x | p x}) :
    P.real {ω | p (X ω)} = μ.real {x | p x} :=
  hX.measureReal_eq hp

theorem p1_5 : p1_5_stmt := by
  have hprob : IsProbabilityMeasure jointMeasure15 := by
    unfold jointMeasure15
    infer_instance
  have hXlaw : HasLaw (fun p : ℝ × ℝ => p.1)
      (ProbabilityTheory.gaussianReal 0 1) jointMeasure15 := by
    refine ⟨by fun_prop, ?_⟩
    simp [jointMeasure15]
  have hYlaw : HasLaw (fun p : ℝ × ℝ => p.2)
      (ProbabilityTheory.gaussianReal 1 1) jointMeasure15 := by
    refine ⟨by fun_prop, ?_⟩
    simp [jointMeasure15]
  have hIndep : IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2)
      jointMeasure15 := by
    unfold jointMeasure15
    simpa using indepFun_prod (μ := ProbabilityTheory.gaussianReal 0 1)
      (ν := ProbabilityTheory.gaussianReal 1 1) measurable_id measurable_id
  have hSum : HasLaw (fun p : ℝ × ℝ => p.1 + p.2)
      (ProbabilityTheory.gaussianReal 1 2) jointMeasure15 := by
    have h := hIndep.hasLaw_fun_add hXlaw hYlaw
    rw [ProbabilityTheory.gaussianReal_conv_gaussianReal] at h
    have hm : ((0 : ℝ) + 1) = 1 := by norm_num
    have hv : ((1 : ℝ≥0) + 1) = 2 := by norm_num
    simpa [hm, hv] using h
  have hYneg : HasLaw (fun p : ℝ × ℝ => -p.2)
      (ProbabilityTheory.gaussianReal (-1) 1) jointMeasure15 := by
    have h := ProbabilityTheory.gaussianReal_neg hYlaw
    convert h using 1
  have hIndepNeg : IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => -p.2)
      jointMeasure15 := hIndep.neg_right
  have hDiff : HasLaw (fun p : ℝ × ℝ => p.1 + (-p.2))
      (ProbabilityTheory.gaussianReal (-1) 2) jointMeasure15 := by
    have h := hIndepNeg.hasLaw_fun_add hXlaw hYneg
    rw [ProbabilityTheory.gaussianReal_conv_gaussianReal] at h
    have hm : ((0 : ℝ) + -1) = -1 := by norm_num
    have hv : ((1 : ℝ≥0) + 1) = 2 := by norm_num
    simpa [hm, hv] using h
  have hSumIic : MeasurableSet {x : ℝ | x ≤ 1} := measurableSet_Iic
  have hDiff0Iic : MeasurableSet {x : ℝ | x ≤ 0} := measurableSet_Iic
  have hDiff1Iic : MeasurableSet {x : ℝ | x ≤ 1} := measurableSet_Iic
  have hSum0Iic : MeasurableSet {x : ℝ | x ≤ 0} := measurableSet_Iic
  have h1 : jointMeasure15.real {p : ℝ × ℝ | p.1 + p.2 ≤ 1} = 1 / 2 := by
    have h := hSum.measureReal_eq (p := fun x : ℝ => x ≤ 1) hSumIic
    rw [h]
    change (ProbabilityTheory.gaussianReal 1 2).real (Set.Iic (1 : ℝ)) = 1 / 2
    rw [gaussianReal_real_Iic_eq (by norm_num : (2 : ℝ≥0) ≠ 0) 1]
    have harg : (1 - (1 : ℝ)) / Real.sqrt (((2 : ℝ≥0) : ℝ)) = 0 := by simp
    rw [harg, standard_Iic_zero]
  have h2 : jointMeasure15.real {p : ℝ × ℝ | p.1 - p.2 ≤ 0} ≠ 1 / 2 := by
    have hset : {p : ℝ × ℝ | p.1 - p.2 ≤ 0} = {p : ℝ × ℝ | p.1 + (-p.2) ≤ 0} := by
      ext p; simp [sub_eq_add_neg]
    rw [hset]
    have h := hDiff.measureReal_eq (p := fun x : ℝ => x ≤ 0) hDiff0Iic
    rw [h]
    change (ProbabilityTheory.gaussianReal (-1) 2).real (Set.Iic (0 : ℝ)) ≠ 1 / 2
    rw [gaussianReal_real_Iic_eq (by norm_num : (2 : ℝ≥0) ≠ 0) 0]
    have hpos : (0 : ℝ) < (0 - (-1)) / Real.sqrt (((2 : ℝ≥0) : ℝ)) :=
      div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hlt := standard_strictMono hpos
    dsimp only at hlt
    rw [standard_Iic_zero] at hlt
    intro heq
    linarith
  have h3 : jointMeasure15.real {p : ℝ × ℝ | p.1 - p.2 ≤ 1} ≠ 1 / 2 := by
    have hset : {p : ℝ × ℝ | p.1 - p.2 ≤ 1} = {p : ℝ × ℝ | p.1 + (-p.2) ≤ 1} := by
      ext p; simp [sub_eq_add_neg]
    rw [hset]
    have h := hDiff.measureReal_eq (p := fun x : ℝ => x ≤ 1) hDiff1Iic
    rw [h]
    change (ProbabilityTheory.gaussianReal (-1) 2).real (Set.Iic (1 : ℝ)) ≠ 1 / 2
    rw [gaussianReal_real_Iic_eq (by norm_num : (2 : ℝ≥0) ≠ 0) 1]
    have hpos : (0 : ℝ) < (1 - (-1)) / Real.sqrt (((2 : ℝ≥0) : ℝ)) :=
      div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hlt := standard_strictMono hpos
    dsimp only at hlt
    rw [standard_Iic_zero] at hlt
    intro heq
    linarith
  have h4 : jointMeasure15.real {p : ℝ × ℝ | p.1 + p.2 ≤ 0} ≠ 1 / 2 := by
    have h := hSum.measureReal_eq (p := fun x : ℝ => x ≤ 0) hSum0Iic
    rw [h]
    change (ProbabilityTheory.gaussianReal 1 2).real (Set.Iic (0 : ℝ)) ≠ 1 / 2
    rw [gaussianReal_real_Iic_eq (by norm_num : (2 : ℝ≥0) ≠ 0) 0]
    have hneg : (0 - 1) / Real.sqrt (((2 : ℝ≥0) : ℝ)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hlt := standard_strictMono hneg
    dsimp only at hlt
    rw [standard_Iic_zero] at hlt
    intro heq
    linarith
  exact ⟨hprob, h1, h2, h3, h4⟩

end

end awesome_exams.ma212.midterm.y2023_fall.p1_5
