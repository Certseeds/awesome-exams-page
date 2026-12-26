module

public import awesome_exams.ma212.final.y2019_spring.p3_4.statement
import awesome_exams.ma212.sampling
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

private lemma measurable_sampleMean34 (n : ℕ) : Measurable (sampleMean34 n) := by
  unfold sampleMean34
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, x i) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) ?_
    intro i _
    exact measurable_pi_apply i
  exact measurable_const.mul hsum

private lemma measurable_sampleVar34 (n : ℕ) : Measurable (sampleVar34 n) := by
  unfold sampleVar34
  have hsum : Measurable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (x i - sampleMean34 n x) ^ 2) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) ?_
    intro i _
    exact ((measurable_pi_apply i).sub (measurable_sampleMean34 n)).pow_const 2
  exact measurable_const.mul hsum

private lemma measurable_sampleSd34 (n : ℕ) : Measurable (sampleSd34 n) := by
  unfold sampleSd34
  exact Real.continuous_sqrt.measurable.comp (measurable_sampleVar34 n)

private lemma measurable_meanPivot (n : ℕ) (μ : ℝ) :
    Measurable (meanPivot n μ) := by
  unfold meanPivot
  exact ((measurable_sampleMean34 n).sub measurable_const).div
    ((measurable_sampleSd34 n).div measurable_const)

private lemma measurable_varPivot (n : ℕ) (v : ℝ≥0) :
    Measurable (varPivot n v) := by
  unfold varPivot
  exact (measurable_const.mul (measurable_sampleVar34 n)).div measurable_const

private lemma le_div_iff_le_div {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    c ≤ a / b ↔ b ≤ a / c := by
  rw [le_div_iff₀ hb, le_div_iff₀ hc]
  constructor
  · intro h
    simpa [mul_comm] using h
  · intro h
    simpa [mul_comm] using h

private lemma normal_law_real_map_Iic (n : ℕ) (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    (normalSampleLaw n μ v).real {x : Fin n → ℝ | meanPivot n μ x ≤ c} =
      (Measure.map (meanPivot n μ) (normalSampleLaw n μ v)).real (Set.Iic c) := by
  have hpre : {x : Fin n → ℝ | meanPivot n μ x ≤ c} =
      meanPivot n μ ⁻¹' Set.Iic c := rfl
  rw [hpre, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_meanPivot n μ) measurableSet_Iic]

private lemma normal_law_real_map_Ici (n : ℕ) (μ : ℝ) (v : ℝ≥0) (d : ℝ) :
    (normalSampleLaw n μ v).real {x : Fin n → ℝ | d ≤ varPivot n v x} =
      (Measure.map (varPivot n v) (normalSampleLaw n μ v)).real (Set.Ici d) := by
  have hpre : {x : Fin n → ℝ | d ≤ varPivot n v x} =
      varPivot n v ⁻¹' Set.Ici d := rfl
  rw [hpre, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_varPivot n v) measurableSet_Ici]

private lemma meanPivot_hasLaw_t_local (n : ℕ) (hn2 : 2 ≤ n) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    Measure.map (meanPivot n μ) (normalSampleLaw n μ v) = tMeasure ((n : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm : 1 ≤ m := by omega
  have hlaw := awesome_exams.ma212.sampling.meanPivot_hasLaw_t m hm μ v hv
  have hfn : meanPivot (m + 1) μ = fun x : Fin (m + 1) → ℝ =>
      (sampling.sampleMean (m + 1) x - μ) /
        (Real.sqrt (sampling.sampleVar (m + 1) x) / Real.sqrt ((m : ℝ) + 1)) := by
    ext x
    have hmean : sampleMean34 (m + 1) x = sampling.sampleMean (m + 1) x := by
      unfold sampleMean34 sampling.sampleMean; ring
    have hvar : sampleVar34 (m + 1) x = sampling.sampleVar (m + 1) x := by
      unfold sampleVar34 sampling.sampleVar; rw [hmean]; ring
    unfold meanPivot sampleSd34
    rw [hmean, hvar]
    push_cast; rfl
  have htm : sampling.tMeasure (m : ℝ) = tMeasure (((m + 1 : ℕ) : ℝ) - 1) := by
    unfold sampling.tMeasure tMeasure sampling.tPDF tPDF
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [hsub]
    congr 1; ext x; rw [ite_eq_left hmpos]
  rw [normalSampleLaw, hfn, hlaw, htm]

private lemma varPivot_hasLaw_chiSq_local (n : ℕ) (hn2 : 2 ≤ n) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    Measure.map (varPivot n v) (normalSampleLaw n μ v) = chiSqMeasure ((n : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hm : 1 ≤ m := by omega
  have hlaw := awesome_exams.ma212.sampling.varPivot_hasLaw_chiSq m hm μ v hv
  have hfn : varPivot (m + 1) v = fun x : Fin (m + 1) → ℝ =>
      (m : ℝ) * sampling.sampleVar (m + 1) x / (v : ℝ) := by
    ext x
    have hmean : sampleMean34 (m + 1) x = sampling.sampleMean (m + 1) x := by
      unfold sampleMean34 sampling.sampleMean; ring
    have hvar : sampleVar34 (m + 1) x = sampling.sampleVar (m + 1) x := by
      unfold sampleVar34 sampling.sampleVar; rw [hmean]; ring
    unfold varPivot
    rw [hvar]; push_cast; ring
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [normalSampleLaw, hfn, hlaw, chiSqMeasure, hsub]

theorem p3_4_1 : p3_4_1_stmt := by
  intro n hn2 α μ v c hα0 hα1 hv hc
  have hlaw := meanPivot_hasLaw_t_local n hn2 μ v hv
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hprob : (normalSampleLaw n μ v).real
      {x : Fin n → ℝ | meanPivot n μ x ≤ c} = 1 - α := by
    rw [normal_law_real_map_Iic, hlaw]
    exact hc
  refine ⟨hprob, ?_⟩
  intro x hSpos
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrtpos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hDpos : (0 : ℝ) < sampleSd34 n x / Real.sqrt (n : ℝ) :=
    div_pos hSpos hsqrtpos
  have hiff : ∀ μ' : ℝ,
      meanPivot n μ' x ≤ c ↔ lowerConfLimitMean n x c ≤ μ' := by
    intro μ'
    unfold meanPivot lowerConfLimitMean
    rw [div_le_iff₀ hDpos]
    have hmul : c * (sampleSd34 n x / Real.sqrt (n : ℝ)) =
        c * sampleSd34 n x / Real.sqrt (n : ℝ) := by rw [mul_div_assoc]
    rw [hmul]
    constructor
    · intro h; linarith
    · intro h; linarith
  refine ⟨hiff, ?_⟩
  intro L hL
  have h1 : lowerConfLimitMean n x c ≤ L := by
    have h2 : meanPivot n L x ≤ c := (hL L).mpr le_rfl
    exact (hiff L).mp h2
  have h2 : L ≤ lowerConfLimitMean n x c := by
    have h3 : meanPivot n (lowerConfLimitMean n x c) x ≤ c :=
      (hiff (lowerConfLimitMean n x c)).mpr le_rfl
    exact (hL (lowerConfLimitMean n x c)).mp h3
  exact le_antisymm h2 h1

theorem p3_4_2 : p3_4_2_stmt := by
  intro n hn2 α μ v d hα0 hα1 hv hd
  have hlaw := varPivot_hasLaw_chiSq_local n hn2 μ v hv
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnu_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rcases hd with ⟨hdpos, hdprob⟩
  haveI : IsProbabilityMeasure (chiSqMeasure ((n : ℝ) - 1)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith : 0 < ((n : ℝ) - 1) / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hci_real : (chiSqMeasure ((n : ℝ) - 1)).real (Set.Ici d) = 1 - α := by
    have htot := measureReal_add_measureReal_compl
      (μ := chiSqMeasure ((n : ℝ) - 1)) (s := Set.Iio d) measurableSet_Iio
    rw [Set.compl_Iio] at htot
    have huniv : (chiSqMeasure ((n : ℝ) - 1)).real Set.univ = 1 := probReal_univ
    rw [huniv, hdprob] at htot
    linarith
  have hsample : (normalSampleLaw n μ v).real
      {x : Fin n → ℝ | d ≤ varPivot n v x} = 1 - α := by
    rw [normal_law_real_map_Ici, hlaw]
    exact hci_real
  refine ⟨hsample, hci_real, ?_⟩
  intro x hVpos
  have hWpos : (0 : ℝ) < ((n : ℝ) - 1) * sampleVar34 n x :=
    mul_pos hnu_pos hVpos
  have hiff : ∀ (v' : ℝ≥0), 0 < v' →
      (d ≤ varPivot n v' x ↔ (v' : ℝ) ≤ upperConfLimitVar n x d) := by
    intro v' hv'
    have hv'R : (0 : ℝ) < (v' : ℝ) := by
      exact_mod_cast hv'
    unfold varPivot upperConfLimitVar
    exact le_div_iff_le_div hv'R hdpos
  have hU0pos : (0 : ℝ) < upperConfLimitVar n x d := by
    unfold upperConfLimitVar
    exact div_pos hWpos hdpos
  refine ⟨hiff, ?_⟩
  intro U hU
  have hUpos : (0 : ℝ) < U := by
    by_contra hnot
    have hUle : U ≤ 0 := le_of_not_gt hnot
    have hv : (0 : ℝ) < upperConfLimitVar n x d / 2 := by linarith
    let v' : ℝ≥0 := NNReal.mk (upperConfLimitVar n x d / 2) hv.le
    have hv'R : (v' : ℝ) = upperConfLimitVar n x d / 2 := rfl
    have hvpos : 0 < v' := by
      change (0 : ℝ) < (v' : ℝ)
      rw [hv'R]
      exact hv
    have hLHS : d ≤ varPivot n v' x := by
      refine (hiff v' hvpos).mpr ?_
      rw [hv'R]
      linarith
    have hRHS : (v' : ℝ) ≤ U := (hU v' hvpos).mp hLHS
    rw [hv'R] at hRHS
    linarith
  let vU : ℝ≥0 := NNReal.mk U hUpos.le
  have hvUR : (vU : ℝ) = U := rfl
  have hvUpos : 0 < vU := by
    change (0 : ℝ) < (vU : ℝ)
    rw [hvUR]
    exact hUpos
  have hLHS : d ≤ varPivot n vU x := (hU vU hvUpos).mpr le_rfl
  have h1 : U ≤ upperConfLimitVar n x d := by
    have := (hiff vU hvUpos).mp hLHS
    rwa [hvUR] at this
  have h2 : upperConfLimitVar n x d ≤ U := by
    let vU0 : ℝ≥0 := NNReal.mk (upperConfLimitVar n x d) hU0pos.le
    have hvU0R : (vU0 : ℝ) = upperConfLimitVar n x d := rfl
    have hvU0pos : 0 < vU0 := by
      change (0 : ℝ) < (vU0 : ℝ)
      rw [hvU0R]
      exact hU0pos
    have hL : d ≤ varPivot n vU0 x := (hiff vU0 hvU0pos).mpr le_rfl
    have := (hU vU0 hvU0pos).mp hL
    rwa [hvU0R] at this
  exact le_antisymm h1 h2

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2⟩

end

end awesome_exams.ma212.final.y2019_spring.p3_4
