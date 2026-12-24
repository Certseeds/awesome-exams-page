module

public import awesome_exams.ma212.final.y2019_spring.p3_5.statement
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.Lemma
import Aesop.Main
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p3_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

private noncomputable def stdN : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)

private lemma Phi_eq_stdN (x : ℝ) : Phi x = stdN.real (Set.Iic x) := by
  unfold Phi stdN
  rfl

private lemma stdN_isProbability : IsProbabilityMeasure stdN := by
  unfold stdN
  infer_instance

private lemma stdN_nullSingleton : NullSingletonClass stdN := by
  unfold stdN
  exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)

private lemma stdN_isOpenPos : Measure.IsOpenPosMeasure stdN := by
  unfold stdN
  have h : volume ≪ ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  exact MeasureTheory.Measure.AbsolutelyContinuous.isOpenPosMeasure h

private lemma stdN_cdf_strictMono :
    StrictMono (fun a : ℝ => stdN.real (Set.Iic a)) := by
  haveI : IsProbabilityMeasure stdN := stdN_isProbability
  haveI : NullSingletonClass stdN := stdN_nullSingleton
  intro a b hab
  haveI : Measure.IsOpenPosMeasure stdN := stdN_isOpenPos
  have hIoo_pos : 0 < stdN.real (Set.Ioo a b) := by
    have h : 0 < stdN (Set.Ioo a b) := (Measure.measure_Ioo_pos stdN).mpr hab
    rw [measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt h) (measure_ne_top _ _)
  have hdiff_set : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · intro h
      exact ⟨not_le.mp h.2, h.1⟩
    · intro h
      exact ⟨h.2, not_le.mpr h.1⟩
  have hIoc_pos : 0 < stdN.real (Set.Ioc a b) := by
    have hsubset : Set.Ioo a b ⊆ Set.Ioc a b := Set.Ioo_subset_Ioc_self
    have hle := measureReal_mono (μ := stdN) hsubset
    linarith
  have hdiff := measureReal_sdiff (μ := stdN)
    (s₁ := Set.Iic b) (s₂ := Set.Iic a)
    (fun x hx => le_trans hx hab.le) measurableSet_Iic
  rw [hdiff_set] at hdiff
  linarith

private lemma stdN_map_neg : stdN.map (fun x : ℝ => -x) = stdN := by
  unfold stdN
  simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))

private lemma stdN_upperTail_eq_one_sub_cdf (a : ℝ) :
    stdN.real (Set.Ioi a) = 1 - stdN.real (Set.Iic a) := by
  haveI : IsProbabilityMeasure stdN := stdN_isProbability
  have htot := measureReal_add_measureReal_compl
    (μ := stdN) (s := Set.Iic a) measurableSet_Iic
  rw [Set.compl_Iic] at htot
  rw [probReal_univ] at htot
  linarith

private lemma stdN_Ioo_neg_eq (a : ℝ) (ha : 0 < a) :
    stdN.real (Set.Ioo (-a) a) = 2 * stdN.real (Set.Iic a) - 1 := by
  haveI : IsProbabilityMeasure stdN := stdN_isProbability
  haveI : NullSingletonClass stdN := stdN_nullSingleton
  have hIio : stdN.real (Set.Iio a) = stdN.real (Set.Iic a) :=
    measureReal_congr MeasureTheory.Iio_ae_eq_Iic
  have hIic_neg : stdN.real (Set.Iic (-a)) = stdN.real (Set.Iio (-a)) :=
    (measureReal_congr MeasureTheory.Iio_ae_eq_Iic).symm
  have hsymm : stdN.real (Set.Iio (-a)) = stdN.real (Set.Ioi a) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    calc stdN.real (Set.Iio (-a))
        = stdN.real ((fun x : ℝ => -x) ⁻¹' Set.Ioi a) := by rw [hpre]
      _ = (stdN.map (fun x : ℝ => -x)).real (Set.Ioi a) :=
          (MeasureTheory.map_measureReal_apply
            (by fun_prop : Measurable fun x : ℝ => -x) measurableSet_Ioi).symm
      _ = stdN.real (Set.Ioi a) := by rw [stdN_map_neg]
  have hunion : Set.Iio a = Set.Iic (-a) ∪ Set.Ioo (-a) a := by
    ext x
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h
      by_cases hx : x ≤ -a
      · exact Or.inl hx
      · exact Or.inr ⟨lt_of_not_ge hx, h⟩
    · rintro (h | h)
      · linarith
      · linarith
  have hdisj : Disjoint (Set.Iic (-a)) (Set.Ioo (-a) a) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ioo] at hx1 hx2
    linarith [hx1, hx2.1]
  have hunion_real := measureReal_union (μ := stdN) hdisj measurableSet_Ioo
  rw [← hunion] at hunion_real
  have hcdf_compl := stdN_upperTail_eq_one_sub_cdf a
  linarith

private lemma gaussianReal_affine_map_real (μ : ℝ) (c : ℝ) (v : ℝ≥0)
    (hv : v = NNReal.mk (c ^ 2) (sq_nonneg c)) :
    (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).map (fun z : ℝ => μ + c * z)
      = ProbabilityTheory.gaussianReal μ v := by
  have h1 : (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).map (fun z : ℝ => c * z)
      = ProbabilityTheory.gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c)) := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul
      (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (c := c)
    simpa using h
  calc (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).map (fun z : ℝ => μ + c * z)
      = ((ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).map (fun z : ℝ => c * z)).map
          (fun x : ℝ => μ + x) := by
        rw [Measure.map_map (g := fun x : ℝ => μ + x)
          (f := fun z : ℝ => c * z) (by fun_prop) (by fun_prop)]
        rfl
    _ = (ProbabilityTheory.gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c))).map
          (fun x : ℝ => μ + x) := by rw [h1]
    _ = ProbabilityTheory.gaussianReal (0 + μ) (NNReal.mk (c ^ 2) (sq_nonneg c)) :=
        ProbabilityTheory.gaussianReal_map_const_add
          (μ := (0 : ℝ)) (v := NNReal.mk (c ^ 2) (sq_nonneg c)) (y := μ)
    _ = ProbabilityTheory.gaussianReal μ (NNReal.mk (c ^ 2) (sq_nonneg c)) := by
        rw [zero_add]
    _ = ProbabilityTheory.gaussianReal μ v := by rw [← hv]

private lemma charFun_gauss_pow (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    (charFun (ProbabilityTheory.gaussianReal μ v) t) ^ n =
      charFun (ProbabilityTheory.gaussianReal ((n : ℝ) * μ) ((n : ℝ≥0) * v)) t := by
  rw [ProbabilityTheory.charFun_gaussianReal, ProbabilityTheory.charFun_gaussianReal]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma charFun_sum_pi_gaussian (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    charFun
      ((Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal μ v)).map
        (fun ω : Fin n → ℝ => ∑ i, ω i))
      = charFun
          (ProbabilityTheory.gaussianReal ((n : ℝ) * μ) ((n : ℝ≥0) * v)) := by
  funext t
  have h := congrFun (ProbabilityTheory.charFun_map_sum_pi_eq_prod
    (fun _ : Fin n => ProbabilityTheory.gaussianReal μ v)) t
  rw [h]
  simp only [Finset.prod_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact charFun_gauss_pow n μ v t

private lemma sum_pi_eq_gaussian (n : ℕ) (μ : ℝ) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal μ v)).map
      (fun ω : Fin n → ℝ => ∑ i, ω i)
      = ProbabilityTheory.gaussianReal ((n : ℝ) * μ) ((n : ℝ≥0) * v) := by
  apply Measure.ext_of_charFun
  exact charFun_sum_pi_gaussian n μ v

private noncomputable def var35 (n : ℕ) : ℝ≥0 :=
  NNReal.mk (36 / (n : ℝ)) (div_nonneg (by norm_num) (Nat.cast_nonneg n))

private lemma meanLaw35_eq_gaussian (n : ℕ) (hn : 0 < n) :
    meanLaw35 n = ProbabilityTheory.gaussianReal (17 / 5) (var35 n) := by
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum := sum_pi_eq_gaussian n (17 / 5) (36 : ℝ≥0)
  have hmean_map : meanLaw35 n =
      (Measure.map (fun ω : Fin n → ℝ => ∑ i, ω i) (normalSampleLaw35 n)).map
        (fun x : ℝ => (1 / (n : ℝ)) * x) := by
    unfold meanLaw35 normalSampleLaw35 sampleMean35
    rw [Measure.map_map (g := fun x : ℝ => (1 / (n : ℝ)) * x)
      (f := fun ω : Fin n → ℝ => ∑ i, ω i) (by fun_prop) (by fun_prop)]
    rfl
  rw [hmean_map]
  change (Measure.map (fun ω : Fin n → ℝ => ∑ i, ω i)
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal (17 / 5) (36 : ℝ≥0)))).map
      (fun x : ℝ => (1 / (n : ℝ)) * x) = _
  rw [hsum]
  rw [ProbabilityTheory.gaussianReal_map_const_mul (c := 1 / (n : ℝ))]
  apply ProbabilityTheory.gaussianReal_ext_iff.mpr
  constructor
  · field_simp [hnposR.ne'] <;> ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_ofNat, var35]
    field_simp [hnposR.ne'] <;> ring

private lemma probMeanInInterval_eq (n : ℕ) (hn : 0 < n) :
    probMeanInInterval n = 2 * Phi (Real.sqrt (n : ℝ) / 3) - 1 := by
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrtpos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnposR
  let c : ℝ := 6 / Real.sqrt (n : ℝ)
  have hcpos : (0 : ℝ) < c := div_pos (by norm_num) hsqrtpos
  have hc_sq : c ^ 2 = 36 / (n : ℝ) := by
    unfold c
    rw [div_pow, Real.sq_sqrt hnposR.le]
    norm_num
  have hv : var35 n = NNReal.mk (c ^ 2) (sq_nonneg c) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mk, var35]
    rw [hc_sq]
  have haffine := gaussianReal_affine_map_real (17 / 5) c (var35 n) hv
  unfold probMeanInInterval
  rw [meanLaw35_eq_gaussian n hn, ← haffine]
  have hmeas : Measurable (fun z : ℝ => (17 / 5) + c * z) := by fun_prop
  rw [map_measureReal_apply hmeas measurableSet_Ioo]
  have hpre : (fun z : ℝ => (17 / 5) + c * z) ⁻¹' Set.Ioo (7 / 5) (27 / 5)
      = Set.Ioo (-(Real.sqrt (n : ℝ) / 3)) (Real.sqrt (n : ℝ) / 3) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioo]
    have hcs : c * Real.sqrt (n : ℝ) = 6 := by
      unfold c
      field_simp [hsqrtpos.ne']
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : -2 < c * z := by linarith
      have h2' : c * z < 2 := by linarith
      have h1'' : -2 * Real.sqrt (n : ℝ) < c * z * Real.sqrt (n : ℝ) :=
        mul_lt_mul_of_pos_right h1' hsqrtpos
      have h2'' : c * z * Real.sqrt (n : ℝ) < 2 * Real.sqrt (n : ℝ) :=
        mul_lt_mul_of_pos_right h2' hsqrtpos
      have hcz : c * z * Real.sqrt (n : ℝ) = 6 * z := by
        calc c * z * Real.sqrt (n : ℝ) = z * (c * Real.sqrt (n : ℝ)) := by ring
          _ = z * 6 := by rw [hcs]
          _ = 6 * z := by ring
      rw [hcz] at h1'' h2''
      constructor <;> linarith
    · rintro ⟨hz1, hz2⟩
      have hz1' : -2 * Real.sqrt (n : ℝ) < 6 * z := by linarith
      have hz2' : 6 * z < 2 * Real.sqrt (n : ℝ) := by linarith
      have hbit : c * z = (6 * z) / Real.sqrt (n : ℝ) := by
        unfold c
        field_simp [hsqrtpos.ne']
      constructor
      · rw [hbit]
        have hlt : (-2 : ℝ) < (6 * z) / Real.sqrt (n : ℝ) := by
          rw [lt_div_iff₀ hsqrtpos]
          linarith
        linarith
      · rw [hbit]
        have hlt : (6 * z) / Real.sqrt (n : ℝ) < 2 := by
          rw [div_lt_iff₀ hsqrtpos]
          linarith
        linarith
  rw [hpre]
  have ha : (0 : ℝ) < Real.sqrt (n : ℝ) / 3 := div_pos hsqrtpos (by norm_num)
  have hstd : (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) = stdN := by
    unfold stdN
    rfl
  rw [hstd, stdN_Ioo_neg_eq (Real.sqrt (n : ℝ) / 3) ha, ← Phi_eq_stdN]

private lemma Phi_strictMono : StrictMono Phi := by
  intro a b hab
  rw [Phi_eq_stdN, Phi_eq_stdN]
  exact stdN_cdf_strictMono hab

theorem p3_5 : p3_5_stmt := by
  intro q hq hqlow hqhigh
  rcases hq with ⟨hq0, hq1, hPhiq⟩
  have hqpos : (0 : ℝ) < q := lt_trans (by norm_num) hqlow
  constructor
  · intro n hn
    exact probMeanInInterval_eq n hn
  · intro n hn
    rw [probMeanInInterval_eq n hn]
    have hstep1 : (19 / 20 : ℝ) ≤ 2 * Phi (Real.sqrt (n : ℝ) / 3) - 1 ↔
        (39 / 40 : ℝ) ≤ Phi (Real.sqrt (n : ℝ) / 3) := by
      constructor <;> intro h <;> linarith
    have hstep2 : (39 / 40 : ℝ) ≤ Phi (Real.sqrt (n : ℝ) / 3) ↔
        q ≤ Real.sqrt (n : ℝ) / 3 := by
      have hmono := Phi_strictMono.monotone
      constructor
      · intro h
        rcases lt_trichotomy (Real.sqrt (n : ℝ) / 3) q with hlt | heq | hgt
        · have := Phi_strictMono hlt
          rw [hPhiq] at this
          linarith
        · exact heq.symm.le
        · exact hgt.le
      · intro hqle
        rw [← hPhiq]
        exact hmono hqle
    have hstep3 : q ≤ Real.sqrt (n : ℝ) / 3 ↔ (3 * q) ^ 2 ≤ (n : ℝ) := by
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hq3 : (0 : ℝ) ≤ 3 * q := by linarith
      constructor
      · intro h
        have h3 : 3 * q ≤ Real.sqrt (n : ℝ) := by linarith
        exact (Real.le_sqrt hq3 hnR).mp h3
      · intro h
        have h3 : 3 * q ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt hq3 hnR).mpr h
        linarith
    have hstep4 : (3 * q) ^ 2 ≤ (n : ℝ) ↔ 35 ≤ n := by
      constructor
      · intro h
        by_contra hnot
        have hn34 : n ≤ 34 := by omega
        have hnR34 : (n : ℝ) ≤ 34 := by exact_mod_cast hn34
        have hgt34 : (34 : ℝ) < (3 * q) ^ 2 := by nlinarith [hqlow, hqpos]
        linarith
      · intro h35
        have hnR35 : (35 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h35
        have hlt35 : (3 * q) ^ 2 < 35 := by nlinarith [hqhigh, hqpos]
        linarith
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

end

end awesome_exams.ma212.final.y2019_spring.p3_5
