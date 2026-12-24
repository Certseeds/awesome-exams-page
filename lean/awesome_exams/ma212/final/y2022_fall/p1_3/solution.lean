module

public import awesome_exams.ma212.final.y2022_fall.p1_3.statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p1_3

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal Real

public section

/-! ### 选项 (C) 的证明 -/

private lemma poisson_hasSum_id (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ)) (r : ℝ) := by
  let f : ℕ → ℝ := fun n =>
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have hf : HasSum f 1 := ProbabilityTheory.hasSum_one_poissonMeasure r
  have hg : HasSum (fun n : ℕ => (r : ℝ) * f n) (r : ℝ) := by
    simpa using hf.mul_left (r : ℝ)
  have hpt : (fun n : ℕ => f (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => (r : ℝ) * f n := by
    funext n
    simp only [f]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hfac, hn1]
  have hg' : HasSum (fun n : ℕ => f (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    have hpt' : (fun n : ℕ => (r : ℝ) * f n) =
        fun n : ℕ => f (n + 1) * ((n + 1 : ℕ) : ℝ) := hpt.symm
    simpa [hpt'] using hg
  have hmain : HasSum (fun n : ℕ => f n * (n : ℝ))
      ((r : ℝ) + ∑ i ∈ Finset.range 1, f i * (i : ℝ)) :=
    (hasSum_nat_add_iff (f := fun n : ℕ => f n * (n : ℝ)) 1).mp hg'
  simpa using hmain

private lemma integral_id_poissonReal (r : ℝ≥0) :
    ∫ x : ℝ, x ∂poissonReal r = (r : ℝ) := by
  change ∫ x : ℝ, x ∂((ProbabilityTheory.poissonMeasure r).map
    (Nat.cast : ℕ → ℝ)) = (r : ℝ)
  rw [MeasureTheory.integral_map (μ := ProbabilityTheory.poissonMeasure r)
    (φ := (Nat.cast : ℕ → ℝ)) (f := fun x : ℝ => x)
    (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
    aestronglyMeasurable_id]
  rw [ProbabilityTheory.integral_poissonMeasure (r := r) (f := fun n : ℕ => (n : ℝ))]
  simp only [smul_eq_mul]
  exact (poisson_hasSum_id r).tsum_eq

private lemma integrable_id_poissonReal (r : ℝ≥0) :
    Integrable (fun x : ℝ => x) (poissonReal r) := by
  change Integrable (fun x : ℝ => x)
    ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))
  have hcomp : Integrable ((fun x : ℝ => x) ∘ (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.poissonMeasure r) := by
    rw [ProbabilityTheory.integrable_poissonMeasure_iff]
    have hsum := (poisson_hasSum_id r).summable
    refine hsum.congr ?_
    intro n
    simp only [Function.comp_apply, Real.norm_eq_abs, Nat.cast_nonneg, abs_of_nonneg]
  rw [MeasureTheory.integrable_map_measure (μ := ProbabilityTheory.poissonMeasure r)
    (f := (Nat.cast : ℕ → ℝ)) (g := fun x : ℝ => x)
    aestronglyMeasurable_id
    (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable]
  exact hcomp

private lemma optionC_holds : optionC := by
  intro lam Ω _ μ _ X hm hInd hmap
  have hint0int : ∫ x : Ω, X 0 x ∂μ = (lam : ℝ) := by
    have hmapint : ∫ x : Ω, X 0 x ∂μ = ∫ y : ℝ, y ∂(μ.map (X 0)) :=
      (MeasureTheory.integral_map (μ := μ) (φ := X 0) (f := fun y : ℝ => y)
        (hm 0).aemeasurable aestronglyMeasurable_id).symm
    rw [hmap 0] at hmapint
    rw [hmapint]
    exact integral_id_poissonReal lam
  have hint : Integrable (X 0) μ := by
    have hg : AEStronglyMeasurable (fun y : ℝ => y) (μ.map (X 0)) := by
      rw [hmap 0]
      exact aestronglyMeasurable_id
    have hleft : Integrable (fun y : ℝ => y) (μ.map (X 0)) := by
      rw [hmap 0]
      exact integrable_id_poissonReal lam
    exact (MeasureTheory.integrable_map_measure (μ := μ) (f := X 0)
      (g := fun y : ℝ => y) hg (hm 0).aemeasurable).mp hleft
  have hindep : Pairwise (Function.onFun (fun x1 x2 => x1 ⟂ᵢ[μ] x2) X) :=
    fun _ _ hij => hInd.indepFun hij
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ := fun i =>
    IdentDistrib.mk (hm i).aemeasurable (hm 0).aemeasurable
      ((hmap i).trans (hmap 0).symm)
  have hae := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  have hae' : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 (lam : ℝ)) := by
    filter_upwards [hae] with ω hω
    rw [hint0int] at hω
    refine hω.congr' ?_
    filter_upwards with n
    ring
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae ?_ hae'
  intro n
  apply Measurable.aestronglyMeasurable
  exact Measurable.const_mul (Finset.measurable_sum (Finset.range n)
    (fun i _ => hm i)) (1 / (n : ℝ))

/-! ### 通用反证辅助引理 -/

private lemma not_tendstoInMeasure_of_lower_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℕ → Ω → ℝ) (c : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hlb : ∀ n : ℕ, 1 ≤ n → δ ≤ μ.real {ω : Ω | (1 : ℝ) ≤ ‖f n ω - c‖}) :
    ¬ TendstoInMeasure μ f atTop (fun _ => c) := by
  intro htend
  have h0 : Tendsto
      (fun n : ℕ => μ.real {ω : Ω | (1 : ℝ) ≤ ‖f n ω - c‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp htend) 1 zero_lt_one
  have hev : ∀ᶠ n : ℕ in atTop, μ.real {ω : Ω | (1 : ℝ) ≤ ‖f n ω - c‖} < δ :=
    h0.eventually (Iio_mem_nhds hδ)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hge := hlb (max N 1) (le_max_right N 1)
  have hlt := hN (max N 1) (le_max_left N 1)
  linarith

/-! ### 选项 (A) 的反例：独立高斯序列 $X_i \sim N(0, 4^i)$ -/

private lemma sq_succ_le_four_pow (m : ℕ) : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hstep : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc ((k + 1 + 1 : ℕ) : ℝ) ^ 2
        = ((k + 2 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ 4 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (4 : ℝ) ^ (k + 1) := by ring

private lemma gaussian01_Ici_one_pos :
    0 < (gaussianReal 0 1).real (Set.Ici (1 : ℝ)) := by
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ici (1 : ℝ) := fun x hx => le_of_lt hx.1
  have hmono : (gaussianReal 0 1).real (Set.Ioo (1 : ℝ) 2) ≤
      (gaussianReal 0 1).real (Set.Ici (1 : ℝ)) :=
    measureReal_mono hsub
  have hcpos : 0 < gaussianPDFReal 0 1 2 := by
    unfold gaussianPDFReal
    positivity
  have hge_pdf : ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      ENNReal.ofReal (gaussianPDFReal 0 1 2) ≤ gaussianPDF 0 1 x := by
    intro x hx
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    have hsq : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hexp : Real.exp (-(2 - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤
        Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
      apply Real.exp_le_exp.mpr
      simp only [NNReal.coe_one, mul_one, sub_zero]
      linarith
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hlow : gaussianPDFReal 0 1 2 ≤ (gaussianReal 0 1).real (Set.Ioo (1 : ℝ) 2) := by
    rw [Measure.real_def,
      gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0) (Set.Ioo (1 : ℝ) 2)]
    have hlint : ∫⁻ _ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (gaussianPDFReal 0 1 2) ≤
        ∫⁻ x in Set.Ioo (1 : ℝ) 2, gaussianPDF 0 1 x :=
      setLIntegral_mono (measurable_gaussianPDF 0 1) hge_pdf
    have hfin : (∫⁻ x in Set.Ioo (1 : ℝ) 2, gaussianPDF 0 1 x) ≠ ∞ := by
      simpa [gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)] using
        measure_ne_top (gaussianReal 0 1) (Set.Ioo (1 : ℝ) 2)
    have hto := ENNReal.toReal_mono hfin hlint
    calc gaussianPDFReal 0 1 2
        = (∫⁻ _ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (gaussianPDFReal 0 1 2)).toReal := by
          rw [setLIntegral_const, Real.volume_Ioo]
          norm_num [ENNReal.toReal_ofReal hcpos.le]
      _ ≤ (∫⁻ x in Set.Ioo (1 : ℝ) 2, gaussianPDF 0 1 x).toReal := hto
  exact lt_of_lt_of_le hcpos (le_trans hlow hmono)

private lemma not_optionA : ¬ optionA := by
  intro hA
  let P : ℕ → Measure ℝ := fun i => gaussianReal 0 ((4 : ℝ≥0) ^ i)
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi P
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hm : ∀ i : ℕ, Measurable (X i) := fun i => measurable_pi_apply i
  have hInd : iIndepFun X μ :=
    iIndepFun_infinitePi (P := P) (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hmap : ∀ i : ℕ, μ.map (X i) = P i := fun i =>
    (measurePreserving_eval_infinitePi P i).map_eq
  have hint : ∀ i : ℕ, Integrable (X i) μ := by
    intro i
    have h1 : Integrable (fun x : ℝ => x) (P i) := by
      dsimp [P]
      exact (memLp_id_gaussianReal 1).integrable le_rfl
    have h1' : Integrable (fun x : ℝ => x) (μ.map (X i)) := by
      rw [hmap i]
      exact h1
    exact (integrable_map_measure aestronglyMeasurable_id (hm i).aemeasurable).mp h1'
  have hmean : ∀ i : ℕ, ∫ ω, X i ω ∂μ = 0 := by
    intro i
    have h := (integral_map (μ := μ) (φ := X i) (f := fun x : ℝ => x)
      (hm i).aemeasurable aestronglyMeasurable_id).symm
    rw [hmap i] at h
    rw [h]
    dsimp [P]
    exact integral_id_gaussianReal
  have htend := hA 0 (ℕ → ℝ) μ X hm hInd hint hmean
  have hsum_law : ∀ n : ℕ,
      μ.map (fun ω => ∑ i ∈ Finset.range n, X i ω) =
        gaussianReal 0 (∑ i ∈ Finset.range n, (4 : ℝ≥0) ^ i) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, gaussianReal_zero_var]
      rw [Measure.map_const, measure_univ, one_smul]
    | succ k ih =>
      have hsplit : (fun ω : ℕ → ℝ => ∑ i ∈ Finset.range (k + 1), X i ω) =
          (fun ω => ∑ i ∈ Finset.range k, X i ω) + X k := by
        funext ω
        simp [Finset.sum_range_succ]
      rw [hsplit, Finset.sum_range_succ]
      have hind_k : IndepFun (fun ω => ∑ i ∈ Finset.range k, X i ω) (X k) μ := by
        have h := hInd.indepFun_finsetSum_of_notMem hm
          (Finset.notMem_range_self (n := k))
        convert h using 1
        funext ω
        simp [Finset.sum_apply]
      have hlaw1 : HasLaw (fun ω => ∑ i ∈ Finset.range k, X i ω)
          (gaussianReal 0 (∑ i ∈ Finset.range k, (4 : ℝ≥0) ^ i)) μ :=
        ⟨(Finset.measurable_sum _ fun i _ => hm i).aemeasurable, ih⟩
      have hlaw2 : HasLaw (X k) (gaussianReal 0 ((4 : ℝ≥0) ^ k)) μ :=
        ⟨(hm k).aemeasurable, hmap k⟩
      simpa using gaussianReal_add_gaussianReal_of_indepFun hind_k hlaw1 hlaw2
  refine not_tendstoInMeasure_of_lower_bound μ
    (fun n ω => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) 0
    gaussian01_Ici_one_pos (fun n hn => ?_) htend
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let V : ℝ≥0 := ∑ i ∈ Finset.range n, (4 : ℝ≥0) ^ i
  let c_n : ℝ≥0 := ⟨(1 / (n : ℝ)) ^ 2, sq_nonneg _⟩
  let v_n : ℝ≥0 := c_n * V
  have hmean_law : μ.map (fun ω => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) =
      gaussianReal 0 v_n := by
    have hcomp : μ.map (fun ω => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) =
        (μ.map (fun ω => ∑ i ∈ Finset.range n, X i ω)).map
          (fun y : ℝ => (1 / (n : ℝ)) * y) := by
      rw [Measure.map_map (measurable_const_mul _)
        (Finset.measurable_sum _ fun i _ => hm i)]
      rfl
    rw [hcomp, hsum_law n, gaussianReal_map_const_mul]
    simp only [mul_zero, v_n, c_n, V]
    rfl
  have hv_ge : (1 : ℝ) ≤ (v_n : ℝ) := by
    have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (Nat.sub_lt hn Nat.one_pos)
    have hterm : (4 : ℝ) ^ (n - 1) ≤ (V : ℝ) := by
      have hle : (4 : ℝ≥0) ^ (n - 1) ≤ V :=
        Finset.single_le_sum (f := fun i => (4 : ℝ≥0) ^ i) (fun _ _ => bot_le) hmem
      exact_mod_cast hle
    have hsq : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n - 1) := by
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
      simpa [hsub] using sq_succ_le_four_pow (n - 1)
    have hprod : (1 / (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 = 1 := by
      field_simp [hn_pos.ne']
    calc (1 : ℝ) = (1 / (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 := hprod.symm
      _ ≤ (1 / (n : ℝ)) ^ 2 * (4 : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ ≤ (1 / (n : ℝ)) ^ 2 * (V : ℝ) :=
        mul_le_mul_of_nonneg_left hterm (sq_nonneg _)
      _ = (v_n : ℝ) := by
        rfl
  let σ : ℝ := Real.sqrt (v_n : ℝ)
  have hσ_ge : 1 ≤ σ := by
    dsimp [σ]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hv_ge
  have hscale : (gaussianReal 0 1).map (fun z : ℝ => σ * z) = gaussianReal 0 v_n := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    change σ ^ 2 = (v_n : ℝ)
    exact Real.sq_sqrt (NNReal.coe_nonneg v_n)
  have hmeas_bar :
      Measurable (fun ω : ℕ → ℝ => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) :=
    (Finset.measurable_sum _ fun i _ => hm i).const_mul _
  have hset_meas : MeasurableSet {y : ℝ | (1 : ℝ) ≤ ‖y - 0‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have hstep1 : μ.real {ω : ℕ → ℝ |
      (1 : ℝ) ≤ ‖(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω - 0‖} =
      (gaussianReal 0 1).real {z : ℝ | (1 : ℝ) ≤ ‖σ * z - 0‖} := by
    have h1 := map_measureReal_apply hmeas_bar hset_meas (μ := μ)
    have h2 := map_measureReal_apply (measurable_const_mul σ) hset_meas (μ := gaussianReal 0 1)
    rw [hmean_law] at h1
    rw [hscale] at h2
    exact (h1.symm.trans h2)
  rw [hstep1]
  refine measureReal_mono (fun z hz => ?_)
  simp only [Set.mem_Ici] at hz
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (le_trans zero_le_one hσ_ge), abs_of_nonneg (le_trans zero_le_one hz)]
  nlinarith

/-! ### 选项 (B) 的反例：重尾离散分布 $P(X = 2^k) = 2^{-(k+1)}$ -/

private noncomputable def heavyDiscrete : Measure ℝ :=
  Measure.sum (fun k : ℕ =>
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ k))

private lemma hasSum_half_pow_succ : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hmul := h.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
  rw [hval] at hmul
  refine hmul.congr_fun fun k => ?_
  rw [pow_succ']

private lemma isProbabilityMeasure_heavyDiscrete : IsProbabilityMeasure heavyDiscrete := by
  constructor
  rw [heavyDiscrete, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hasSum_half_pow_succ.summable,
    hasSum_half_pow_succ.tsum_eq, ENNReal.ofReal_one]

private lemma isDiscreteMeasure_heavyDiscrete : IsDiscreteMeasure heavyDiscrete := by
  refine ⟨Set.range (fun k : ℕ => (2 : ℝ) ^ k), Set.countable_range _, ?_⟩
  have hmeas : MeasurableSet (Set.range (fun k : ℕ => (2 : ℝ) ^ k))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  rw [heavyDiscrete, Measure.sum_apply _ hmeas]
  have hzero : ∀ k : ℕ,
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ k))
        (Set.range (fun j : ℕ => (2 : ℝ) ^ j))ᶜ = 0 := by
    intro k
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
      Set.indicator_of_notMem (by simp)]
    simp
  simp_rw [hzero]
  simp

private lemma heavyDiscrete_Ici_zero : heavyDiscrete (Set.Ici (0 : ℝ)) = 1 := by
  have : IsProbabilityMeasure heavyDiscrete := isProbabilityMeasure_heavyDiscrete
  have hzero : heavyDiscrete (Set.Iio (0 : ℝ)) = 0 := by
    rw [heavyDiscrete, Measure.sum_apply _ measurableSet_Iio]
    have hterm : ∀ k : ℕ,
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ k))
          (Set.Iio (0 : ℝ)) = 0 := by
      intro k
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_notMem (by
          simp only [Set.mem_Iio, not_lt]
          positivity)]
      simp
    simp_rw [hterm]
    simp
  have hcomp : Set.Ici (0 : ℝ) = (Set.Iio (0 : ℝ))ᶜ := by ext x; simp
  rw [hcomp, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, hzero, tsub_zero]

private lemma exists_pow_two_between {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, x ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  have hex : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    refine ⟨n, le_trans hn ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  classical
  let k := Nat.find hex
  have hk : x ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  refine ⟨k, hk, ?_⟩
  cases hk0 : k with
  | zero =>
    rw [pow_zero]
    linarith
  | succ m =>
    have hlt : ¬ x ≤ (2 : ℝ) ^ m := Nat.find_min hex (by omega)
    have hlt' : (2 : ℝ) ^ m < x := not_le.mp hlt
    rw [pow_succ']
    linarith

private lemma heavyDiscrete_Ici_ge {x : ℝ} (hx : 1 ≤ x) :
    1 / (4 * x) ≤ heavyDiscrete.real (Set.Ici x) := by
  have : IsProbabilityMeasure heavyDiscrete := isProbabilityMeasure_heavyDiscrete
  obtain ⟨k, hk1, hk2⟩ := exists_pow_two_between hx
  have hsingle : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ≤ heavyDiscrete (Set.Ici x) := by
    rw [heavyDiscrete, Measure.sum_apply _ measurableSet_Ici]
    have hle := le_tsum (f := fun j : ℕ =>
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) • Measure.dirac ((2 : ℝ) ^ j)) (Set.Ici x)) k
    simpa [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_mem (show (2 : ℝ) ^ k ∈ Set.Ici x from hk1)] using hle
  have hreal : (1 / 2 : ℝ) ^ (k + 1) ≤ heavyDiscrete.real (Set.Ici x) := by
    rw [Measure.real_def]
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) hsingle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hbound : 1 / (4 * x) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hx_pos : 0 < x := by linarith
    have heq : (1 / 2 : ℝ) ^ (k + 1) = 1 / (2 * (2 : ℝ) ^ k) := by
      rw [pow_succ', one_div, inv_pow, ← mul_inv, one_div]
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact le_trans hbound hreal

private lemma one_sub_pow_le_exp {a : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha1 : a / (n : ℝ) ≤ 1) :
    (1 - a / (n : ℝ)) ^ n ≤ Real.exp (-a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbase : 0 ≤ 1 - a / (n : ℝ) := by linarith
  have hstep : 1 - a / (n : ℝ) ≤ Real.exp (-(a / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(a / (n : ℝ)))]
  calc (1 - a / (n : ℝ)) ^ n
      ≤ (Real.exp (-(a / (n : ℝ)))) ^ n := pow_le_pow_left₀ hbase hstep n
    _ = Real.exp ((n : ℝ) * (-(a / (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-a) := by
      congr 1
      field_simp [hn_pos.ne']

private lemma not_optionB : ¬ optionB := by
  intro hB
  have : IsProbabilityMeasure heavyDiscrete := isProbabilityMeasure_heavyDiscrete
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => heavyDiscrete)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hm : ∀ i : ℕ, Measurable (X i) := fun i => measurable_pi_apply i
  have hInd : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ => heavyDiscrete) (X := fun _ (x : ℝ) => x)
      (fun _ => measurable_id)
  have hmap : ∀ i : ℕ, μ.map (X i) = heavyDiscrete := fun i =>
    (measurePreserving_eval_infinitePi (fun _ => heavyDiscrete) i).map_eq
  obtain ⟨c, htend⟩ :=
    hB heavyDiscrete isDiscreteMeasure_heavyDiscrete (ℕ → ℝ) μ X hm hInd hmap
  let B : ℝ := max c 0 + 1
  have hB1 : 1 ≤ B := by
    dsimp [B]
    linarith [le_max_right c 0]
  have hBc : c + 1 ≤ B := by
    dsimp [B]
    linarith [le_max_left c 0]
  have hδ : 0 < 1 - Real.exp (-(1 / (4 * B))) := by
    have hBpos : 0 < B := by linarith
    have hneg : -(1 / (4 * B)) < 0 := neg_lt_zero.mpr (by positivity)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  refine not_tendstoInMeasure_of_lower_bound μ
    (fun n ω => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) c hδ (fun n hn => ?_) htend
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let E_nn : Set (ℕ → ℝ) := (Finset.range n : Set ℕ).pi (fun _ => Set.Ici (0 : ℝ))
  let E_sm : Set (ℕ → ℝ) := (Finset.range n : Set ℕ).pi (fun _ => Set.Iio ((n : ℝ) * B))
  have hE_nn : μ E_nn = 1 := by
    dsimp [μ, E_nn]
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ici)]
    simp [heavyDiscrete_Ici_zero]
  have hE_sm : μ.real E_sm = (heavyDiscrete.real (Set.Iio ((n : ℝ) * B))) ^ n := by
    rw [Measure.real_def]
    dsimp [μ, E_sm]
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio)]
    simp [Measure.real_def, ENNReal.toReal_pow]
  have hsub : E_nn \ E_sm ⊆
      {ω : ℕ → ℝ |
        (1 : ℝ) ≤ ‖(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω - c‖} := by
    intro ω ⟨hω_nn, hω_not_sm⟩
    simp only [E_nn, Set.mem_pi, Finset.mem_coe, Set.mem_Ici] at hω_nn
    simp only [E_sm, Set.mem_pi, Finset.mem_coe, Set.mem_Iio, not_forall, not_lt] at hω_not_sm
    rcases hω_not_sm with ⟨i, hi, hxi⟩
    have hsum_ge : (n : ℝ) * B ≤ ∑ j ∈ Finset.range n, X j ω := by
      have hsingle : X i ω ≤ ∑ j ∈ Finset.range n, X j ω :=
        Finset.single_le_sum (f := fun j => X j ω) (fun j hj => hω_nn j hj) hi
      exact le_trans hxi hsingle
    have hbar_ge : B ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, X j ω := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * B) = B := by field_simp [hn_pos.ne']
      linarith
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
    have hdiff : 1 ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, X j ω - c := by linarith
    exact le_trans hdiff (le_abs_self _)
  have hdiff_ge : 1 - μ.real E_sm ≤ μ.real (E_nn \ E_sm) := by
    have hcompl : μ.real E_nn = 1 := by rw [Measure.real_def, hE_nn]; simp
    have h1 : E_nn = (E_nn \ E_sm) ∪ (E_nn ∩ E_sm) := by
      ext x; by_cases hx : x ∈ E_sm <;> simp
    have hmeas_sm : MeasurableSet E_sm :=
      MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_Iio)
    have hmeas_nn : MeasurableSet E_nn :=
      MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_Ici)
    have hdisj : Disjoint (E_nn \ E_sm) (E_nn ∩ E_sm) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx1.2 hx2.2
    have hadd : μ.real E_nn = μ.real (E_nn \ E_sm) + μ.real (E_nn ∩ E_sm) := by
      conv_lhs => rw [h1]
      exact measureReal_union hdisj (hmeas_nn.inter hmeas_sm)
    have hinter : μ.real (E_nn ∩ E_sm) ≤ μ.real E_sm :=
      measureReal_mono Set.inter_subset_right
    linarith
  have hnB_ge : 1 ≤ (n : ℝ) * B := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have htail := heavyDiscrete_Ici_ge hnB_ge
  have hIio : heavyDiscrete.real (Set.Iio ((n : ℝ) * B)) =
      1 - heavyDiscrete.real (Set.Ici ((n : ℝ) * B)) := by
    have hcomp : Set.Iio ((n : ℝ) * B) = (Set.Ici ((n : ℝ) * B))ᶜ := by ext x; simp
    rw [hcomp, measureReal_compl measurableSet_Ici, probReal_univ]
  have hIio_le :
      heavyDiscrete.real (Set.Iio ((n : ℝ) * B)) ≤ 1 - (1 / (4 * B)) / (n : ℝ) := by
    rw [hIio]
    have hrew : (1 / (4 * B)) / (n : ℝ) = 1 / (4 * ((n : ℝ) * B)) := by
      rw [div_div]; congr 1; ring
    rw [hrew]
    linarith
  have hpow_le :
      (heavyDiscrete.real (Set.Iio ((n : ℝ) * B))) ^ n ≤ Real.exp (-(1 / (4 * B))) := by
    have h1 := pow_le_pow_left₀ measureReal_nonneg hIio_le n
    have h2 : (1 - (1 / (4 * B)) / (n : ℝ)) ^ n ≤ Real.exp (-(1 / (4 * B))) := by
      apply one_sub_pow_le_exp hn
      have hrew : (1 / (4 * B)) / (n : ℝ) = 1 / (4 * ((n : ℝ) * B)) := by
        rw [div_div]; congr 1; ring
      rw [hrew]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    exact le_trans h1 h2
  have hmono := measureReal_mono hsub (μ := μ)
  linarith [hdiff_ge, hE_sm, hpow_le, hmono]

/-! ### 选项 (D) 的反例：标准柯西分布 `cauchyMeasure 0 1` -/

private lemma hasContinuousDensity_cauchy01 :
    HasContinuousDensity (cauchyMeasure 0 1) := by
  refine ⟨cauchyPDFReal 0 1, measurable_cauchyPDFReal 0 1,
    fun x => (cauchyPDF_pos 0 (by norm_num : (1 : ℝ≥0) ≠ 0) x).le, ?_⟩
  rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rfl

private lemma cauchy01_map_neg :
    (cauchyMeasure 0 1).map (fun x : ℝ => -x) = cauchyMeasure 0 1 := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have : (volume : Measure ℝ).IsNegInvariant := by infer_instance
  have hvol : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self volume
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_neg hA,
    withDensity_apply _ (hA.preimage measurable_neg), withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_indicator (hA.preimage measurable_neg)]
  have h := lintegral_map (μ := volume)
    (f := A.indicator (cauchyPDF 0 1)) (g := fun x : ℝ => -x)
    ((measurable_cauchyPDF 0 1).indicator hA) measurable_neg
  have heven : ∀ x : ℝ, cauchyPDF 0 1 (-x) = cauchyPDF 0 1 x := by
    intro x
    simp [cauchyPDF, cauchyPDFReal]
  have hRHS : (fun x : ℝ => (A.indicator (cauchyPDF 0 1)) (-x)) =
      ((fun x : ℝ => -x) ⁻¹' A).indicator (cauchyPDF 0 1) := by
    funext x
    by_cases hx : -x ∈ A
    · have hx' : x ∈ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', heven x]
    · have hx' : x ∉ (fun x : ℝ => -x) ⁻¹' A := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hvol, hRHS] at h
  exact h.symm

private lemma cauchy01_Ici_ge {T : ℝ} (hT : 1 ≤ T) :
    1 / (2 * Real.pi * T) ≤ (cauchyMeasure 0 1).real (Set.Ici T) := by
  have hTpos : 0 < T := by linarith
  have hsub : Set.Ioi T ⊆ Set.Ici T := fun _ hx => le_of_lt hx
  have hmono : (cauchyMeasure 0 1).real (Set.Ioi T) ≤ (cauchyMeasure 0 1).real (Set.Ici T) :=
    measureReal_mono hsub
  have hval : 1 / (2 * Real.pi * T) ≤ (cauchyMeasure 0 1).real (Set.Ioi T) := by
    rw [Measure.real_def, cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      withDensity_apply _ measurableSet_Ioi]
    have hlow_int : ∫⁻ x in Set.Ioi T, ENNReal.ofReal ((2 * Real.pi)⁻¹ * x ^ (-2 : ℝ)) ≤
        ∫⁻ x in Set.Ioi T, cauchyPDF 0 1 x := by
      apply setLIntegral_mono (measurable_cauchyPDF 0 1)
      intro x hx
      have hx1 : 1 < x := lt_of_le_of_lt hT hx
      have hxpos : 0 < x := by linarith
      rw [cauchyPDF]
      apply ENNReal.ofReal_le_ofReal
      rw [cauchyPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, one_pow]
      have hpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_two]
      rw [hpow]
      have hden : x ^ 2 + 1 ≤ 2 * x ^ 2 := by nlinarith [hx1]
      have hinv : (2 * x ^ 2)⁻¹ ≤ (x ^ 2 + 1)⁻¹ := inv_anti₀ (by positivity) hden
      calc (2 * Real.pi)⁻¹ * (x ^ 2)⁻¹
          = Real.pi⁻¹ * (2 * x ^ 2)⁻¹ := by ring
        _ ≤ Real.pi⁻¹ * (x ^ 2 + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
    have hfin : (∫⁻ x in Set.Ioi T, cauchyPDF 0 1 x) ≠ ∞ := by
      simpa [cauchyMeasure_of_scale_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
        withDensity_apply _ measurableSet_Ioi] using
        measure_ne_top (cauchyMeasure 0 1) (Set.Ioi T)
    have hto := ENNReal.toReal_mono hfin hlow_int
    have hcalc : (∫⁻ x in Set.Ioi T,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * x ^ (-2 : ℝ))).toReal =
        1 / (2 * Real.pi * T) := by
      have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi T)]
          fun x : ℝ => (2 * Real.pi)⁻¹ * x ^ (-2 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxpos : 0 < x := lt_trans hTpos hx
        positivity
      rw [← integral_eq_lintegral_of_nonneg_ae hnonneg (by fun_prop),
        integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hTpos]
      have hpow : T ^ (-2 + 1 : ℝ) = T⁻¹ := by
        rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hpow]
      field_simp [Real.pi_pos.ne', hTpos.ne']
      norm_num
    linarith
  exact le_trans hval hmono

private lemma not_optionD : ¬ optionD := by
  intro hD
  let ν : Measure ℝ := cauchyMeasure 0 1
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ν)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hm : ∀ i : ℕ, Measurable (X i) := fun i => measurable_pi_apply i
  have hInd : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ => ν) (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hmap : ∀ i : ℕ, μ.map (X i) = ν := fun i =>
    (measurePreserving_eval_infinitePi (fun _ => ν) i).map_eq
  obtain ⟨c, htend⟩ := hD ν hasContinuousDensity_cauchy01 (ℕ → ℝ) μ X hm hInd hmap
  let M : ℝ := |c| + 1
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [abs_nonneg c]
  have hMpos : 0 < M := by linarith
  let δ : ℝ := (1 / 2 : ℝ) * (1 - Real.exp (-(1 / (2 * Real.pi * M))))
  have hδ : 0 < δ := by
    dsimp [δ]
    have hneg : -(1 / (2 * Real.pi * M)) < 0 := neg_lt_zero.mpr (by positivity)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  refine not_tendstoInMeasure_of_lower_bound μ
    (fun n ω => (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) c hδ (fun n hn => ?_) htend
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let T : ℝ := (n : ℝ) * M
  have hT1 : 1 ≤ T := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [T]
    nlinarith
  have hTpos : 0 < T := by linarith
  let S_n : (ℕ → ℝ) → ℝ := fun ω => ∑ j ∈ Finset.range n, X j ω
  let Target : Set (ℕ → ℝ) := {ω : ℕ → ℝ | T ≤ |S_n ω - (n : ℝ) * c|}
  have hTarget_sub : Target ⊆
      {ω : ℕ → ℝ |
        (1 : ℝ) ≤ ‖(1 / (n : ℝ)) * ∑ j ∈ Finset.range n, X j ω - c‖} := by
    intro ω hω
    simp only [Target, Set.mem_ofPred_eq, S_n] at hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
    have hrew : (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, X j ω - c =
        (∑ j ∈ Finset.range n, X j ω - (n : ℝ) * c) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hrew, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos]
    calc (1 : ℝ) * (n : ℝ) ≤ (n : ℝ) * M := by nlinarith
      _ = T := rfl
      _ ≤ |∑ j ∈ Finset.range n, X j ω - (n : ℝ) * c| := hω
  let A : ℕ → Set (ℕ → ℝ) := fun i => {ω | ∀ j ∈ Finset.range i, |X j ω| < T}
  let E : ℕ → Set (ℕ → ℝ) := fun i => A i ∩ {ω | T ≤ |X i ω|}
  let R : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ∑ j ∈ (Finset.range n).erase i, X j ω
  let Gpos : ℕ → Set (ℕ → ℝ) := fun i => A i ∩ {ω | 0 ≤ R i ω - (n : ℝ) * c}
  let Gneg : ℕ → Set (ℕ → ℝ) := fun i => A i ∩ {ω | R i ω - (n : ℝ) * c < 0}
  have hν_neg : ν.real (Set.Iic (-T)) = ν.real (Set.Ici T) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici T = Set.Iic (-T) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Ici]
    dsimp [ν]
    rw [cauchy01_map_neg]
  have hν_abs : ν.real {x : ℝ | T ≤ |x|} = 2 * ν.real (Set.Ici T) := by
    have hset : {x : ℝ | T ≤ |x|} = Set.Iic (-T) ∪ Set.Ici T := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
    have hdisj : Disjoint (Set.Iic (-T)) (Set.Ici T) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      simp only [Set.mem_Iic] at h1
      simp only [Set.mem_Ici] at h2
      linarith
    rw [hset, measureReal_union hdisj measurableSet_Ici, hν_neg]
    ring
  have hstep_i : ∀ i ∈ Finset.range n,
      μ.real (E i) ≤ 2 * μ.real (E i ∩ Target) := by
    intro i hi
    have hdisj_fin : Disjoint ((Finset.range n).erase i) {i} := by
      rw [Finset.disjoint_singleton_right]
      exact Finset.notMem_erase i _
    have hind_rest : IndepFun
        (fun ω (j : ((Finset.range n).erase i : Set ℕ)) => X j ω)
        (fun ω => X i ω) μ := by
      have h1 := hInd.indepFun_finset ((Finset.range n).erase i) {i} hdisj_fin hm
      exact h1.comp measurable_id (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
    let rest : (ℕ → ℝ) → (((Finset.range n).erase i : Set ℕ) → ℝ) :=
      fun ω j => X j ω
    have hA_pre : ∃ S : Set ((((Finset.range n).erase i : Set ℕ) → ℝ)),
        MeasurableSet S ∧ A i = rest ⁻¹' S := by
      let S : Set ((((Finset.range n).erase i : Set ℕ) → ℝ)) :=
        {y | ∀ j : ((Finset.range n).erase i : Set ℕ), (j : ℕ) < i → |y j| < T}
      refine ⟨S, ?_, ?_⟩
      · have hS_eq : S = ⋂ j : {j : ((Finset.range n).erase i : Set ℕ) // (j : ℕ) < i},
            {y : (((Finset.range n).erase i : Set ℕ) → ℝ) | |y j.1| < T} := by
          ext y
          simp [S]
        rw [hS_eq]
        exact MeasurableSet.iInter fun j =>
          measurableSet_lt (by fun_prop) measurable_const
      · ext ω
        simp only [A, Set.mem_ofPred_eq, Finset.mem_range, Set.mem_preimage, S, rest]
        constructor
        · intro h j hj
          exact h j.1 hj
        · intro h j hj
          have hi_lt : i < n := Finset.mem_range.mp hi
          have hj_mem : j ∈ (Finset.range n).erase i :=
            Finset.mem_erase.mpr ⟨Nat.ne_of_lt hj, Finset.mem_range.mpr (lt_trans hj hi_lt)⟩
          exact h ⟨j, hj_mem⟩ hj
    rcases hA_pre with ⟨S_A, hSA_meas, hA_eq⟩
    let R_rest : ((((Finset.range n).erase i : Set ℕ) → ℝ)) → ℝ :=
      fun y => ∑ j : ((Finset.range n).erase i : Set ℕ), y j
    have hR_meas : Measurable R_rest := by
      unfold R_rest
      fun_prop
    have hR_comp : ∀ ω, R i ω = R_rest (rest ω) := by
      intro ω
      dsimp [R, R_rest, rest]
      exact (Finset.sum_coe_sort ((Finset.range n).erase i) (fun j => X j ω)).symm
    let S_pos : Set ((((Finset.range n).erase i : Set ℕ) → ℝ)) :=
      S_A ∩ {y | 0 ≤ R_rest y - (n : ℝ) * c}
    let S_neg : Set ((((Finset.range n).erase i : Set ℕ) → ℝ)) :=
      S_A ∩ {y | R_rest y - (n : ℝ) * c < 0}
    have hSpos_meas : MeasurableSet S_pos :=
      hSA_meas.inter (measurableSet_le measurable_const (hR_meas.sub measurable_const))
    have hSneg_meas : MeasurableSet S_neg :=
      hSA_meas.inter (measurableSet_lt (hR_meas.sub measurable_const) measurable_const)
    have hGpos_eq : Gpos i = rest ⁻¹' S_pos := by
      ext ω
      simp [Gpos, hA_eq, S_pos, hR_comp]
    have hGneg_eq : Gneg i = rest ⁻¹' S_neg := by
      ext ω
      simp [Gneg, hA_eq, S_neg, hR_comp]
    have hind_mul : ∀ (U : Set ((((Finset.range n).erase i : Set ℕ) → ℝ))) (V : Set ℝ),
        MeasurableSet U → MeasurableSet V →
        μ.real (rest ⁻¹' U ∩ X i ⁻¹' V) = μ.real (rest ⁻¹' U) * ν.real V := by
      intro U V hU hV
      have h := ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul hind_rest U V hU hV
      have h1 : (μ (X i ⁻¹' V)).toReal = ν.real V := by
        rw [← Measure.real_def, ← map_measureReal_apply (hm i) hV, hmap i]
      rw [Measure.real_def, h, ENNReal.toReal_mul, ← Measure.real_def, h1]
    have hE_val : μ.real (E i) = μ.real (A i) * ν.real {x : ℝ | T ≤ |x|} := by
      have hV : MeasurableSet {x : ℝ | T ≤ |x|} :=
        measurableSet_le measurable_const (by fun_prop)
      change μ.real (A i ∩ X i ⁻¹' {x : ℝ | T ≤ |x|}) = _
      rw [hA_eq]
      exact hind_mul S_A {x : ℝ | T ≤ |x|} hSA_meas hV
    have hpos_val : μ.real (Gpos i ∩ {ω | T ≤ X i ω}) =
        μ.real (Gpos i) * ν.real (Set.Ici T) := by
      change μ.real (Gpos i ∩ X i ⁻¹' Set.Ici T) = _
      rw [hGpos_eq]
      exact hind_mul S_pos (Set.Ici T) hSpos_meas measurableSet_Ici
    have hneg_val : μ.real (Gneg i ∩ {ω | X i ω ≤ -T}) =
        μ.real (Gneg i) * ν.real (Set.Iic (-T)) := by
      change μ.real (Gneg i ∩ X i ⁻¹' Set.Iic (-T)) = _
      rw [hGneg_eq]
      exact hind_mul S_neg (Set.Iic (-T)) hSneg_meas measurableSet_Iic
    have hsub_union :
        (Gpos i ∩ {ω | T ≤ X i ω}) ∪ (Gneg i ∩ {ω | X i ω ≤ -T}) ⊆
          E i ∩ Target := by
      rintro ω (⟨⟨hAω, hRω⟩, hXω⟩ | ⟨⟨hAω, hRω⟩, hXω⟩)
      · have hSsum : S_n ω = R i ω + X i ω := by
          dsimp [S_n, R]
          rw [add_comm, Finset.add_sum_erase _ _ hi]
        refine ⟨⟨hAω, ?_⟩, ?_⟩
        · simp only [Set.mem_ofPred_eq] at hXω ⊢
          exact le_trans hXω (le_abs_self _)
        · simp only [Target, Set.mem_ofPred_eq] at hRω hXω ⊢
          rw [hSsum]
          have hge : T ≤ R i ω + X i ω - (n : ℝ) * c := by linarith
          exact le_trans hge (le_abs_self _)
      · have hSsum : S_n ω = R i ω + X i ω := by
          dsimp [S_n, R]
          rw [add_comm, Finset.add_sum_erase _ _ hi]
        refine ⟨⟨hAω, ?_⟩, ?_⟩
        · simp only [Set.mem_ofPred_eq] at hXω ⊢
          exact le_trans (by linarith) (neg_le_abs _)
        · simp only [Target, Set.mem_ofPred_eq] at hRω hXω ⊢
          rw [hSsum]
          have hle : R i ω + X i ω - (n : ℝ) * c ≤ -T := by linarith
          exact le_trans (by linarith) (neg_le_abs _)
    have hdisj_pn :
        Disjoint (Gpos i ∩ {ω | T ≤ X i ω}) (Gneg i ∩ {ω | X i ω ≤ -T}) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      have h1' : 0 ≤ R i ω - (n : ℝ) * c := h1.1.2
      have h2' : R i ω - (n : ℝ) * c < 0 := h2.1.2
      linarith
    have hmeas_rest : Measurable rest :=
      measurable_pi_iff.mpr fun j => hm j.1
    have hmeas_Gneg : MeasurableSet (Gneg i) := by
      rw [hGneg_eq]
      exact hmeas_rest hSneg_meas
    have hmeas_neg_part : MeasurableSet (Gneg i ∩ {ω | X i ω ≤ -T}) :=
      hmeas_Gneg.inter (measurableSet_le (hm i) measurable_const)
    have hA_split : μ.real (A i) = μ.real (Gpos i) + μ.real (Gneg i) := by
      have hunion : A i = Gpos i ∪ Gneg i := by
        ext ω
        simp only [Gpos, Gneg, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          rcases le_or_gt 0 (R i ω - (n : ℝ) * c) with hle | hlt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hlt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisjA : Disjoint (Gpos i) (Gneg i) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        have h1' : 0 ≤ R i ω - (n : ℝ) * c := h1.2
        have h2' : R i ω - (n : ℝ) * c < 0 := h2.2
        linarith
      conv_lhs => rw [hunion]
      exact measureReal_union hdisjA hmeas_Gneg
    have hmono := measureReal_mono hsub_union (μ := μ)
    rw [measureReal_union hdisj_pn hmeas_neg_part, hpos_val, hneg_val, hν_neg] at hmono
    rw [hE_val, hν_abs, hA_split]
    linarith
  have hE_disj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) E := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : T ≤ |X i ω| := hωi.2
      have h2 : |X i ω| < T := hωj.1 i (Finset.mem_range.mpr hlt)
      linarith
    · have h1 : T ≤ |X j ω| := hωj.2
      have h2 : |X j ω| < T := hωi.1 j (Finset.mem_range.mpr hgt)
      linarith
  have hE_meas : ∀ i : ℕ, MeasurableSet (E i) := by
    intro i
    have hA_m : MeasurableSet (A i) := by
      have hEq : A i = ⋂ j ∈ (Finset.range i : Set ℕ), {ω : ℕ → ℝ | |X j ω| < T} := by
        ext ω; simp [A]
      rw [hEq]
      exact MeasurableSet.biInter (Finset.range i).countable_toSet fun j _ =>
        measurableSet_lt (by fun_prop) measurable_const
    exact hA_m.inter (measurableSet_le measurable_const (by fun_prop))
  have hT_meas : MeasurableSet Target :=
    measurableSet_le measurable_const (by unfold S_n; fun_prop)
  have hsum_target : ∑ i ∈ Finset.range n, μ.real (E i ∩ Target) ≤ μ.real Target := by
    have hdisj' : Set.PairwiseDisjoint (Finset.range n : Set ℕ) (fun i => E i ∩ Target) :=
      fun i hi j hj hij => (hE_disj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
    rw [← measureReal_biUnion_finset hdisj' (fun i _ => (hE_meas i).inter hT_meas)]
    refine measureReal_mono ?_
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    rcases hω with ⟨_, _, _, hTω⟩
    exact hTω
  have hsum_E : μ.real (⋃ i ∈ Finset.range n, E i) = ∑ i ∈ Finset.range n, μ.real (E i) :=
    measureReal_biUnion_finset hE_disj (fun i _ => hE_meas i)
  have hunion_eq : (⋃ i ∈ Finset.range n, E i) =
      ((Finset.range n : Set ℕ).pi (fun _ => {x : ℝ | |x| < T}))ᶜ := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_compl_iff, Set.mem_pi,
      Set.mem_ofPred_eq, not_forall, not_lt]
    constructor
    · rintro ⟨i, hi, _, hXi⟩
      exact ⟨i, hi, hXi⟩
    · rintro ⟨i, hi, hXi⟩
      classical
      have hex : ∃ j : ℕ, j < n ∧ T ≤ |X j ω| := ⟨i, Finset.mem_range.mp hi, hXi⟩
      let j0 := Nat.find hex
      have hj0 := Nat.find_spec hex
      refine ⟨j0, Finset.mem_range.mpr hj0.1, ?_, hj0.2⟩
      intro k hk
      have hk_lt : k < j0 := Finset.mem_range.mp hk
      have hnot := Nat.find_min hex hk_lt
      have hk_n : k < n := lt_trans hk_lt hj0.1
      push Not at hnot
      exact hnot hk_n
  have hpi_val : μ.real ((Finset.range n : Set ℕ).pi (fun _ => {x : ℝ | |x| < T})) =
      (ν.real {x : ℝ | |x| < T}) ^ n := by
    rw [Measure.real_def]
    dsimp [μ]
    have hV : MeasurableSet {x : ℝ | |x| < T} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [Measure.infinitePi_pi _ (fun _ _ => hV)]
    simp [Measure.real_def, ENNReal.toReal_pow]
  have hunion_val : μ.real (⋃ i ∈ Finset.range n, E i) =
      1 - (ν.real {x : ℝ | |x| < T}) ^ n := by
    rw [hunion_eq, measureReal_compl
      (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ =>
        measurableSet_lt (by fun_prop) measurable_const),
      probReal_univ, hpi_val]
  have hlt_eq : ν.real {x : ℝ | |x| < T} = 1 - ν.real {x : ℝ | T ≤ |x|} := by
    have hcomp : {x : ℝ | |x| < T} = {x : ℝ | T ≤ |x|}ᶜ := by ext x; simp
    rw [hcomp, measureReal_compl (measurableSet_le measurable_const (by fun_prop)), probReal_univ]
  have htail_ge : (1 / (2 * Real.pi * M)) / (n : ℝ) ≤ ν.real {x : ℝ | T ≤ |x|} := by
    have h1 := cauchy01_Ici_ge hT1
    have h2 : ν.real (Set.Ici T) ≤ ν.real {x : ℝ | T ≤ |x|} :=
      measureReal_mono (fun x hx => le_trans hx (le_abs_self x))
    have hrew : (1 / (2 * Real.pi * M)) / (n : ℝ) = 1 / (2 * Real.pi * T) := by
      dsimp [T]
      rw [div_div]; congr 1; ring
    rw [hrew]
    exact le_trans h1 h2
  have hpow_le : (ν.real {x : ℝ | |x| < T}) ^ n ≤ Real.exp (-(1 / (2 * Real.pi * M))) := by
    have hbase_le : ν.real {x : ℝ | |x| < T} ≤ 1 - (1 / (2 * Real.pi * M)) / (n : ℝ) := by
      rw [hlt_eq]
      linarith
    have h1 := pow_le_pow_left₀ measureReal_nonneg hbase_le n
    have h2 : (1 - (1 / (2 * Real.pi * M)) / (n : ℝ)) ^ n ≤
        Real.exp (-(1 / (2 * Real.pi * M))) := by
      apply one_sub_pow_le_exp hn
      have hle1 : ν.real {x : ℝ | T ≤ |x|} ≤ 1 := by
        calc ν.real {x : ℝ | T ≤ |x|} ≤ ν.real Set.univ :=
              measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      exact le_trans htail_ge hle1
    exact le_trans h1 h2
  have hsum_le : ∑ i ∈ Finset.range n, μ.real (E i) ≤
      2 * ∑ i ∈ Finset.range n, μ.real (E i ∩ Target) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep_i
  have hmono_target : μ.real Target ≤
      μ.real {ω : ℕ → ℝ |
        (1 : ℝ) ≤ ‖(1 / (n : ℝ)) * ∑ j ∈ Finset.range n, X j ω - c‖} :=
    measureReal_mono hTarget_sub
  have hgoal_le : δ ≤ μ.real Target := by
    dsimp [δ]
    linarith [hsum_E, hunion_val, hpow_le, hsum_le, hsum_target]
  exact le_trans hgoal_le hmono_target

theorem p1_3 : p1_3_stmt :=
  ⟨optionC_holds, not_optionA, not_optionB, not_optionD⟩

end

end awesome_exams.ma212.final.y2022_fall.p1_3
