module

public import awesome_exams.ma212.final.y2023_spring.p3_6.statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.RealSqrt
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

open MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal Topology

namespace awesome_exams.ma212.final.y2023_spring.p3_6

public section

private lemma real_withDensity (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict s)
    (by filter_upwards with x; exact hf x) (hfm.aestronglyMeasurable.restrict)).symm

private lemma gaussianReal01_eq_withDensity :
    gaussianReal 0 1 =
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
  rfl

private lemma gaussian_real_Iic (x : ℝ) :
    (gaussianReal 0 1).real (Set.Iic x) = ∫ y in Set.Iic x, gaussianPDFReal 0 1 y := by
  rw [gaussianReal01_eq_withDensity,
    real_withDensity (gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
      (measurable_gaussianPDFReal 0 1) measurableSet_Iic]

private lemma gaussian_real_Ioi (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi x) = ∫ y in Set.Ioi x, gaussianPDFReal 0 1 y := by
  rw [gaussianReal01_eq_withDensity,
    real_withDensity (gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
      (measurable_gaussianPDFReal 0 1) measurableSet_Ioi]

private lemma exp_neg_two_gt : (13 / 100 : ℝ) < Real.exp (-2) := by
  have he2 : Real.exp 2 < 100 / 13 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hsq]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [Real.exp_neg]
  exact (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 13 / 100) (Real.exp_pos 2)).mpr (by
    rw [show ((13 / 100 : ℝ)⁻¹) = 100 / 13 by norm_num]
    exact he2)

private lemma tail_bound_constant : (1 / 20 : ℝ) <
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
  have hsqrt : Real.sqrt (2 * Real.pi) < 13 / 5 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 13 / 5)]
    nlinarith [Real.pi_lt_d2]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos_of_pos (by positivity)
  have he := exp_neg_two_gt
  have hrew : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) =
      Real.exp (-2) / Real.sqrt (2 * Real.pi) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [hrew, lt_div_iff₀ hsqrt_pos]
  nlinarith

private lemma gaussian_tail_gt_one_twentieth :
    (1 / 20 : ℝ) < (gaussianReal 0 1).real (Set.Ioi 1) := by
  let m : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
  have hm : (1 / 20 : ℝ) < m := tail_bound_constant
  have hmono : (gaussianReal 0 1).real (Set.Ioc (1 : ℝ) 2) ≤
      (gaussianReal 0 1).real (Set.Ioi 1) := by
    refine measureReal_mono ?_
    intro x hx
    rw [Set.mem_Ioc] at hx
    rw [Set.mem_Ioi]
    exact hx.1
  have hIoc : (gaussianReal 0 1).real (Set.Ioc (1 : ℝ) 2) =
      ∫ x in Set.Ioc (1 : ℝ) 2, gaussianPDFReal 0 1 x := by
    rw [gaussianReal01_eq_withDensity,
      real_withDensity (gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
        (measurable_gaussianPDFReal 0 1) measurableSet_Ioc]
  have hdensity_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioc (1 : ℝ) 2) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hconst_int : IntegrableOn (fun _ : ℝ => m) (Set.Ioc (1 : ℝ) 2) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; norm_num)
  have hge : ∫ x in Set.Ioc (1 : ℝ) 2, m ≤
      ∫ x in Set.Ioc (1 : ℝ) 2, gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on hconst_int hdensity_int measurableSet_Ioc ?_
    intro x hx
    rw [Set.mem_Ioc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : x ≤ 2 := hx.2
    have hgauss : gaussianPDFReal 0 1 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      unfold gaussianPDFReal
      simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [hgauss]
    have hexp : Real.exp (-2) ≤ Real.exp (-x ^ 2 / 2) := by
      rw [Real.exp_le_exp]
      nlinarith
    have hsinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left hexp hsinv
  have hconst_val : ∫ x in Set.Ioc (1 : ℝ) 2, m ∂volume = m := by
    rw [setIntegral_const, smul_eq_mul]
    have hv : volume.real (Set.Ioc (1 : ℝ) 2) = 1 := by
      rw [measureReal_def, Real.volume_Ioc]
      norm_num
    rw [hv, one_mul]
  have : m ≤ (gaussianReal 0 1).real (Set.Ioi 1) := by
    calc m = ∫ x in Set.Ioc (1 : ℝ) 2, m ∂volume := hconst_val.symm
      _ ≤ ∫ x in Set.Ioc (1 : ℝ) 2, gaussianPDFReal 0 1 x := hge
      _ = (gaussianReal 0 1).real (Set.Ioc (1 : ℝ) 2) := hIoc.symm
      _ ≤ (gaussianReal 0 1).real (Set.Ioi 1) := hmono
  linarith

private lemma cdf_std_one_lt :
    cdf (gaussianReal 0 1) 1 < 19 / 20 := by
  rw [cdf_eq_real]
  have hcompl : Set.Iic (1 : ℝ) = (Set.Ioi (1 : ℝ))ᶜ := by
    ext x; simp [Set.mem_Iic, Set.mem_Ioi]
  have hreal : (gaussianReal 0 1).real (Set.Iic 1) =
      1 - (gaussianReal 0 1).real (Set.Ioi 1) := by
    rw [hcompl, measureReal_compl (μ := gaussianReal 0 1) measurableSet_Ioi, probReal_univ]
  rw [hreal]
  have htail := gaussian_tail_gt_one_twentieth
  linarith

private lemma sampleMean_data36 : sampleMean36 data36 = 121 / 5 := by
  unfold sampleMean36 data36
  simp [Fin.sum_univ_four]
  norm_num

private lemma zObserved_eq : zObserved36 = 1 / 2 := by
  unfold zObserved36 zStat36
  rw [sampleMean_data36]
  norm_num

private lemma normalQuantile_gt_half : (1 / 2 : ℝ) < normalQuantile36 (19 / 20) := by
  let S : Set ℝ := {x : ℝ | cdf (gaussianReal 0 1) x ≤ 19 / 20}
  have hmem : (1 : ℝ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq]
    exact le_of_lt (cdf_std_one_lt)
  have hbdd : BddAbove S := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop,
        cdf (gaussianReal 0 1) x ∈ Set.Ioi (19 / 20 : ℝ) :=
      (tendsto_cdf_atTop (gaussianReal 0 1)).eventually
        (Ioi_mem_nhds (by norm_num : (19 / 20 : ℝ) < 1))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨M, fun y hy => ?_⟩
    by_contra h
    have hlt : M < y := lt_of_not_ge h
    have hc := hM y hlt.le
    rw [Set.mem_Ioi] at hc
    have hy' : cdf (gaussianReal 0 1) y ≤ 19 / 20 := hy
    linarith
  have hle : (1 : ℝ) ≤ normalQuantile36 (19 / 20) := by
    unfold normalQuantile36
    exact le_csSup hbdd hmem
  linarith

private lemma continuous_cdf_gaussian01 : Continuous (cdf (gaussianReal 0 1)) := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
  rw [continuous_iff_continuousAt]
  intro x
  have hleft : leftLim (cdf (gaussianReal 0 1)) x = cdf (gaussianReal 0 1) x := by
    have hsing : (gaussianReal 0 1) {x} =
        ENNReal.ofReal (cdf (gaussianReal 0 1) x - leftLim (cdf (gaussianReal 0 1)) x) := by
      have h := StieltjesFunction.measure_singleton (cdf (gaussianReal 0 1)) x
      rw [measure_cdf] at h
      exact h
    rw [measure_singleton (μ := gaussianReal 0 1) x] at hsing
    have hnonneg : 0 ≤ cdf (gaussianReal 0 1) x - leftLim (cdf (gaussianReal 0 1)) x :=
      sub_nonneg.mpr ((monotone_cdf (μ := gaussianReal 0 1)).leftLim_le le_rfl)
    have hle : cdf (gaussianReal 0 1) x - leftLim (cdf (gaussianReal 0 1)) x ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hsing.symm
    linarith
  have hright : rightLim (cdf (gaussianReal 0 1)) x = cdf (gaussianReal 0 1) x :=
    ((cdf (gaussianReal 0 1)).right_continuous x).rightLim_eq
  exact (monotone_cdf (μ := gaussianReal 0 1)).continuousAt_iff_leftLim_eq_rightLim.mpr
    (by rw [hleft, hright])

private lemma cdf_normalQuantile36_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cdf (gaussianReal 0 1) (normalQuantile36 p) = p := by
  let μ : Measure ℝ := gaussianReal 0 1
  let S : Set ℝ := {x : ℝ | cdf μ x ≤ p}
  have hcont : Continuous (cdf μ) := continuous_cdf_gaussian01
  have hne : S.Nonempty := by
    have hev : ∀ᶠ x : ℝ in Filter.atBot, cdf μ x ∈ Set.Iio p :=
      (tendsto_cdf_atBot (μ := μ)).eventually (Iio_mem_nhds hp0)
    obtain ⟨x0, hx0⟩ := hev.exists
    exact ⟨x0, le_of_lt hx0⟩
  have hbdd : BddAbove S := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, cdf μ x ∈ Set.Ioi p :=
      (tendsto_cdf_atTop (μ := μ)).eventually (Ioi_mem_nhds hp1)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨M, fun y hy => ?_⟩
    by_contra hle
    have hlt : M < y := lt_of_not_ge hle
    have hc := hM y hlt.le
    rw [Set.mem_Ioi] at hc
    exact not_lt_of_ge hy hc
  let Q : ℝ := sSup S
  have hupper : ∀ x ∈ S, x ≤ Q := fun x hx => le_csSup hbdd hx
  have hle : cdf μ Q ≤ p := by
    by_contra hnot
    have hpF : p < cdf μ Q := lt_of_not_ge hnot
    have hε : 0 < (cdf μ Q - p) / 2 := by linarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := Q)) _ hε
    have hbound : ∀ x ∈ S, x ≤ Q - δ / 2 := by
      intro x hx
      by_contra hlt
      have hxQ : x ≤ Q := hupper x hx
      have hxgt : Q - δ / 2 < x := lt_of_not_ge hlt
      have hdist : dist x Q < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith : x - Q ≤ 0)]
        linarith
      have hF := hδ hdist
      rw [Real.dist_eq, abs_lt] at hF
      have hxle : cdf μ x ≤ p := hx
      linarith
    have hleQ : Q ≤ Q - δ / 2 := csSup_le hne hbound
    linarith
  have hge : p ≤ cdf μ Q := by
    by_contra hnot
    have hFp : cdf μ Q < p := lt_of_not_ge hnot
    have hε : 0 < (p - cdf μ Q) / 2 := by linarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := Q)) _ hε
    let y : ℝ := Q + δ / 2
    have hdist : dist y Q < δ := by
      rw [Real.dist_eq, show y - Q = δ / 2 by dsimp [y]; ring, abs_of_pos (by linarith)]
      linarith
    have hF := hδ hdist
    rw [Real.dist_eq, abs_lt] at hF
    have hyS : y ∈ S := by
      change cdf μ y ≤ p
      linarith
    have hyQ : y ≤ Q := hupper y hyS
    dsimp [y] at hyQ
    linarith
  exact le_antisymm hle hge

private lemma hasLaw_sum_four_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : ℝ} {v : NNReal} (X : Fin 4 → Ω → ℝ)
    (hLawX : ∀ i : Fin 4, HasLaw (X i) (gaussianReal μ v) P)
    (hIndepX : iIndepFun X P) :
    HasLaw (fun ω : Ω => ∑ i : Fin 4, X i ω) (gaussianReal (4 * μ) (4 * v)) P := by
  let S01 : Ω → ℝ := fun ω => X 0 ω + X 1 ω
  let S23 : Ω → ℝ := fun ω => X 2 ω + X 3 ω
  have h01 : IndepFun (X 0) (X 1) P := hIndepX.indepFun (by decide)
  have h23 : IndepFun (X 2) (X 3) P := hIndepX.indepFun (by decide)
  have hLaw01 : HasLaw S01 (gaussianReal (μ + μ) (v + v)) P :=
    ⟨(hLawX 0).aemeasurable.add (hLawX 1).aemeasurable,
      gaussianReal_add_gaussianReal_of_indepFun h01 (hLawX 0) (hLawX 1)⟩
  have hLaw23 : HasLaw S23 (gaussianReal (μ + μ) (v + v)) P :=
    ⟨(hLawX 2).aemeasurable.add (hLawX 3).aemeasurable,
      gaussianReal_add_gaussianReal_of_indepFun h23 (hLawX 2) (hLawX 3)⟩
  have hIndepBlocks : IndepFun S01 S23 P := by
    let T1 : Finset (Fin 4) := {0, 1}
    let T2 : Finset (Fin 4) := {2, 3}
    have hdisj : Disjoint T1 T2 := by decide
    have hbase := hIndepX.indepFun_finset₀ T1 T2 hdisj (fun i => (hLawX i).aemeasurable)
    have hcomp := hbase.comp
      (φ := fun f : T1 → ℝ => f ⟨0, by decide⟩ + f ⟨1, by decide⟩)
      (ψ := fun f : T2 → ℝ => f ⟨2, by decide⟩ + f ⟨3, by decide⟩)
      (by fun_prop) (by fun_prop)
    exact hcomp
  have hLawSum : HasLaw (S01 + S23)
      (gaussianReal ((μ + μ) + (μ + μ)) ((v + v) + (v + v))) P :=
    ⟨hLaw01.aemeasurable.add hLaw23.aemeasurable,
      gaussianReal_add_gaussianReal_of_indepFun hIndepBlocks hLaw01 hLaw23⟩
  have hfun : (fun ω : Ω => ∑ i : Fin 4, X i ω) = S01 + S23 := by
    ext ω
    simp only [Fin.sum_univ_four, Pi.add_apply, S01, S23]
    ring
  rw [hfun]
  convert hLawSum using 1
  rw [gaussianReal_ext_iff]
  constructor
  · ring
  · apply NNReal.coe_injective
    push_cast
    ring

private lemma hasLaw_zStat36 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : ℝ) (X : Fin 4 → Ω → ℝ)
    (hLawX : ∀ i : Fin 4,
      HasLaw (X i) (gaussianReal μ (Real.toNNReal ((8 / 5 : ℝ) ^ 2))) P)
    (hIndepX : iIndepFun X P) :
    HasLaw (fun ω : Ω => zStat36 (fun i : Fin 4 => X i ω))
      (gaussianReal ((μ - 119 / 5) / (4 / 5)) 1) P := by
  have hsum := hasLaw_sum_four_gaussian X hLawX hIndepX
  have hmean := gaussianReal_const_mul (P := P) hsum ((4 : ℝ)⁻¹)
  have hsub := gaussianReal_sub_const (P := P) hmean (104 / 5 + 3 : ℝ)
  have hdiv := gaussianReal_div_const (P := P) hsub ((8 / 5 : ℝ) / Real.sqrt 4)
  have hfun : (fun ω : Ω => zStat36 (fun i : Fin 4 => X i ω)) =
      fun ω : Ω =>
        (((4 : ℝ)⁻¹ * ∑ i : Fin 4, X i ω) - (104 / 5 + 3 : ℝ)) /
          ((8 / 5 : ℝ) / Real.sqrt 4) := by
    ext ω
    unfold zStat36 sampleMean36
    norm_num
  rw [hfun]
  convert hdiv using 1
  rw [gaussianReal_ext_iff]
  have hsqrt4 : Real.sqrt 4 = 2 := by norm_num
  constructor
  · rw [hsqrt4]
    ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_ofNat, NNReal.coe_mk]
    rw [hsqrt4, Real.coe_toNNReal _ (sq_nonneg _)]
    norm_num

private lemma gaussianReal_real_Ici (δ q : ℝ) :
    (gaussianReal δ 1).real (Set.Ici q) = 1 - cdf (gaussianReal 0 1) (q - δ) := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
  have hshift : gaussianReal δ 1 = (gaussianReal 0 1).map (fun x : ℝ => x + δ) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hshift, map_measureReal_apply_of_aemeasurable (by fun_prop) measurableSet_Ici]
  have hpre : (fun x : ℝ => x + δ) ⁻¹' Set.Ici q = Set.Ici (q - δ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpre]
  have hae : (Set.Ici (q - δ) : Set ℝ) =ᵐ[gaussianReal 0 1] Set.Ioi (q - δ) := by
    have hdiff : Set.Ici (q - δ) \ Set.Ioi (q - δ) = {q - δ} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
    exact MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hdiff]; exact measure_singleton (q - δ),
       by
         have hemp : Set.Ioi (q - δ) \ Set.Ici (q - δ) = ∅ := by
           ext x
           simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ici, Set.mem_empty_iff_false,
             iff_false, not_and, not_not]
           exact le_of_lt
         rw [hemp]; simp⟩
  rw [measureReal_congr hae]
  have hcompl : Set.Ioi (q - δ) = (Set.Iic (q - δ))ᶜ := by
    ext x; simp [Set.mem_Ioi, Set.mem_Iic]
  rw [hcompl, measureReal_compl (μ := gaussianReal 0 1) measurableSet_Iic, probReal_univ,
    ← cdf_eq_real]

theorem p3_6 : p3_6_stmt := by
  refine ⟨sampleMean_data36, zObserved_eq, ?_, ?_⟩
  · unfold RejectClaim36
    rw [zObserved_eq]
    have hq := normalQuantile_gt_half
    linarith
  · intro Ω _ P _ μ X hLawX hIndepX
    have hZ := hasLaw_zStat36 μ X hLawX hIndepX
    have hprob : P.real {ω : Ω | RejectClaim36 (zStat36 (fun i : Fin 4 => X i ω))} =
        1 - cdf (gaussianReal 0 1)
          (normalQuantile36 (19 / 20) - (μ - 119 / 5) / (4 / 5)) := by
      have hmeas : MeasurableSet {x : ℝ | RejectClaim36 x} := by
        simpa [RejectClaim36, Set.Ici] using
          (measurableSet_Ici (a := normalQuantile36 (19 / 20)))
      rw [hZ.measureReal_eq hmeas]
      simpa [RejectClaim36, Set.Ici] using
        gaussianReal_real_Ici ((μ - 119 / 5) / (4 / 5)) (normalQuantile36 (19 / 20))
    have hcdfq : cdf (gaussianReal 0 1) (normalQuantile36 (19 / 20)) = 19 / 20 :=
      cdf_normalQuantile36_eq (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · intro hμ
      subst hμ
      simpa using hZ
    · intro hμ
      rw [hprob]
      have hδ : (μ - 119 / 5) / (4 / 5) ≤ 0 := by linarith
      have hmono : cdf (gaussianReal 0 1) (normalQuantile36 (19 / 20)) ≤
          cdf (gaussianReal 0 1) (normalQuantile36 (19 / 20) - (μ - 119 / 5) / (4 / 5)) :=
        monotone_cdf (μ := gaussianReal 0 1) (by linarith)
      linarith
    · intro hμ
      rw [hprob, hμ]
      norm_num
      linarith

end

end awesome_exams.ma212.final.y2023_spring.p3_6
