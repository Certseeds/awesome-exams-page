module

public import awesome_exams.ma212.final.y2023_spring.p1_5.statement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace awesome_exams.ma212.final.y2023_spring.p1_5

public section

private lemma hasLaw_sum_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (μ : ℝ) (v : NNReal)
    (hLaw : ∀ i : ι, HasLaw (X i) (gaussianReal μ v) P)
    (hIndep : iIndepFun X P) :
    HasLaw (fun ω : Ω => ∑ i : ι, X i ω)
      (gaussianReal ((Fintype.card ι : ℝ) * μ)
        ((Fintype.card ι : NNReal) * v)) P := by
  have hmeas : ∀ i : ι, AEMeasurable (X i) P := fun i => (hLaw i).aemeasurable
  have hmap : Measure.map (fun ω : Ω => ∑ i : ι, X i ω) P =
      gaussianReal ((Fintype.card ι : ℝ) * μ) ((Fintype.card ι : NNReal) * v) := by
    apply Measure.ext_of_charFun
    ext t
    rw [hIndep.charFun_map_fun_sum_eq_prod hmeas, Finset.prod_apply]
    have hprod : (∏ i : ι, charFun (Measure.map (X i) P) t) =
        ∏ _i : ι, charFun (gaussianReal μ v) t := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [(hLaw i).map_eq]
    rw [hprod, Finset.prod_const, Finset.card_univ]
    rw [charFun_gaussianReal, charFun_gaussianReal]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hcard : ((Fintype.card ι : ℝ)) = ((Fintype.card ι : ℕ) : ℝ) := by norm_cast
    rw [hcard]
    push_cast
    ring
  refine ⟨Finset.aemeasurable_fun_sum _ (fun i _ => hmeas i), hmap⟩

private lemma scale_sampleMean_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : ℝ) (X : Fin 4 → Ω → ℝ)
    (hLaw : ∀ i : Fin 4, HasLaw (X i) (gaussianReal μ 25) P)
    (hIndep : iIndepFun X P) :
    HasLaw (fun ω : Ω => sampleMean15 X ω) (gaussianReal μ ((25 : NNReal) / 4)) P := by
  have hsum := hasLaw_sum_gaussian X μ 25 hLaw hIndep
  have hsum' : HasLaw (fun ω : Ω => ∑ i : Fin 4, X i ω)
      (gaussianReal (4 * μ) (100 : NNReal)) P := by
    convert hsum using 1
    norm_num
  have hscale := gaussianReal_const_mul (P := P) (μ := 4 * μ) (v := 100) (X := fun ω : Ω => ∑ i : Fin 4, X i ω)
    hsum' (1 / 4)
  have hfun : (fun ω : Ω => sampleMean15 X ω) =
      fun ω : Ω => (1 / 4) * (∑ i : Fin 4, X i ω) := by
    ext ω
    rfl
  rw [hfun]
  convert hscale using 1
  rw [gaussianReal_ext_iff]
  constructor
  · ring
  · apply NNReal.coe_injective
    simp [NNReal.coe_div]
    norm_num


private lemma gaussianReal_affine (μ : ℝ) (v : NNReal) (hv : 0 < v) :
    gaussianReal μ v =
      (gaussianReal 0 1).map (fun z : ℝ => μ + Real.sqrt (v : ℝ) * z) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hscale : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul (μ := 0) (v := 1) (c := Real.sqrt (v : ℝ))]
    congr 1
    · ring
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
      rw [Real.sq_sqrt (le_of_lt hvpos)]
  have htrans : (gaussianReal 0 v).map (fun y : ℝ => μ + y) = gaussianReal μ v := by
    have h := gaussianReal_map_const_add (μ := (0 : ℝ)) (v := v) (y := μ)
    simpa using h
  rw [← htrans, ← hscale]
  rw [Measure.map_map (by fun_prop : Measurable fun y : ℝ => μ + y)
    (by fun_prop : Measurable fun z : ℝ => Real.sqrt (v : ℝ) * z)]
  congr 1

private lemma cdf_gaussianReal_eq_standard {μ : ℝ} {v : NNReal} (hv : 0 < v) (c : ℝ) :
    cdf (gaussianReal μ v) c =
      cdf (gaussianReal 0 1) ((c - μ) / Real.sqrt (v : ℝ)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hs : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hvpos
  rw [cdf_eq_real (gaussianReal μ v) c, cdf_eq_real (gaussianReal 0 1)
    ((c - μ) / Real.sqrt (v : ℝ))]
  rw [gaussianReal_affine μ v hv]
  rw [map_measureReal_apply_of_aemeasurable
    (f := fun z : ℝ => μ + Real.sqrt (v : ℝ) * z)
    (by fun_prop : AEMeasurable (fun z : ℝ => μ + Real.sqrt (v : ℝ) * z) (gaussianReal 0 1))
    measurableSet_Iic]
  have hset : (fun z : ℝ => μ + Real.sqrt (v : ℝ) * z) ⁻¹' Set.Iic c =
      Set.Iic ((c - μ) / Real.sqrt (v : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro h
      rw [le_div_iff₀ hs]
      linarith
    · intro h
      rw [le_div_iff₀ hs] at h
      linarith
  rw [hset]

private lemma law_real_Ici_eq_one_sub_cdf {μ : ℝ} {v : NNReal} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v).real (Set.Ici c) = 1 - cdf (gaussianReal μ v) c := by
  haveI : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hcompl : Set.Ici c = (Set.Iio c)ᶜ := by
    ext x
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iio, not_lt]
  rw [hcompl, measureReal_compl (μ := gaussianReal μ v) measurableSet_Iio,
    cdf_eq_real, probReal_univ]
  congr 1
  rw [measureReal_congr (Iio_ae_eq_Iic' (μ := gaussianReal μ v) (measure_singleton c))]

private lemma sqrt_25_div_4 : Real.sqrt (((25 : NNReal) / 4 : NNReal) : ℝ) =
    5 / Real.sqrt 4 := by
  have h1 : (((25 : NNReal) / 4 : NNReal) : ℝ) = (5 / 2 : ℝ) ^ 2 := by
    simp [NNReal.coe_div]
    norm_num
  have h2 : Real.sqrt 4 = 2 := by norm_num
  rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2), h2]

private lemma gaussian01_cdf_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  rw [cdf_eq_real]
  have htot := measureReal_add_measureReal_compl
    (μ := gaussianReal 0 1) (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  rw [Set.compl_Iic, probReal_univ] at htot
  have hio : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) :=
    measureReal_congr (Iio_ae_eq_Iic' (μ := gaussianReal 0 1) (measure_singleton 0))
  have hsym : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    calc
      (gaussianReal 0 1).real (Set.Iio (0 : ℝ))
          = (gaussianReal 0 1).real ((fun x : ℝ => -x) ⁻¹' Set.Ioi 0) := by rw [hpre]
      _ = ((gaussianReal 0 1).map (fun x : ℝ => -x)).real (Set.Ioi 0) :=
            (map_measureReal_apply measurable_neg measurableSet_Ioi).symm
      _ = (gaussianReal 0 1).real (Set.Ioi 0) := by rw [hmap]
  linarith

private lemma one_sub_cdf_01_eq_tail {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (gaussianReal 0 1) x =
      1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2) / 2) := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hdiff : cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) 0 =
      (gaussianReal 0 1).real (Set.Ioc 0 x) := by
    rw [cdf_eq_real, cdf_eq_real]
    have hsub : Set.Iic (0 : ℝ) ⊆ Set.Iic x := fun y hy => le_trans hy hx
    have hsdiff : Set.Iic x \ Set.Iic (0 : ℝ) = Set.Ioc 0 x := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
      tauto
    rw [← hsdiff, measureReal_sdiff hsub measurableSet_Iic]
  have hIoc : (gaussianReal 0 1).real (Set.Ioc 0 x) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2) / 2) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
    rw [withDensity_real_apply_eq_integral
      (μ := (volume : Measure ℝ))
      (f := gaussianPDF 0 1)
      (s := Set.Ioc 0 x)
      (measurable_gaussianPDF 0 1).aemeasurable
      (by filter_upwards with y _; exact ENNReal.ofReal_lt_top)
      measurableSet_Ioc.nullMeasurableSet]
    have hto : (∫ t in Set.Ioc 0 x, (gaussianPDF 0 1 t).toReal ∂(volume : Measure ℝ)) =
        ∫ t in Set.Ioc 0 x, gaussianPDFReal 0 1 t ∂(volume : Measure ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      exact ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)
    rw [hto, ← intervalIntegral.integral_of_le hx]
    have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
      intro t
      unfold gaussianPDFReal
      simp [sub_zero, mul_one]
    simp_rw [hpdf]
    exact intervalIntegral.integral_const_mul _ _
  linarith [gaussian01_cdf_zero]

private noncomputable def expNegPoly (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * u ^ k / (Nat.factorial k : ℝ)

private lemma expNegPoly_hasDerivAt (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegPoly (n + 1)) (-(expNegPoly n u)) u := by
  induction n with
  | zero =>
    unfold expNegPoly
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, neg_mul, one_mul]
    have h : HasDerivAt (fun x : ℝ => 1 + -x) (0 + -1) u :=
      (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_neg u)
    simpa [sub_eq_add_neg] using h
  | succ n ih =>
    have hsplit : expNegPoly (n + 2) =
        fun x => expNegPoly (n + 1) x +
          (-1 : ℝ) ^ (n + 2) * x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
      funext x
      unfold expNegPoly
      rw [Finset.sum_range_succ]
    rw [hsplit]
    have hterm : HasDerivAt
        (fun x : ℝ => (-1 : ℝ) ^ (n + 2) * x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
        (-((-1 : ℝ) ^ (n + 1) * u ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))) u := by
      have hp := ((hasDerivAt_pow (n + 2) u).const_mul ((-1 : ℝ) ^ (n + 2))).div_const
        (Nat.factorial (n + 2) : ℝ)
      convert hp using 1
      have hfac : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (n + 1)
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hf1 : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
      rw [hfac, show (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) by rw [pow_succ]; ring,
        show n + 2 - 1 = n + 1 by omega]
      field_simp [hn2, hf1]
    have hadd := ih.add hterm
    convert hadd using 1
    unfold expNegPoly
    rw [Finset.sum_range_succ]
    ring

private lemma expNeg_bounds_nat (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (Even n → Real.exp (-u) ≤ expNegPoly n u) ∧
    (Odd n → expNegPoly n u ≤ Real.exp (-u)) := by
  induction n generalizing u with
  | zero =>
    constructor
    · intro _
      unfold expNegPoly
      rw [show 0 + 1 = 1 by rfl, Finset.sum_range_one]
      norm_num
      exact hu
    · intro h
      exact absurd h (by decide)
  | succ n ih =>
    have hftc : ∀ x : ℝ, 0 ≤ x →
        Real.exp (-x) - expNegPoly (n + 1) x =
          ∫ s in (0 : ℝ)..x, (expNegPoly n s - Real.exp (-s)) := by
      intro x _
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun y : ℝ => Real.exp (-y) - expNegPoly (n + 1) y)
            (expNegPoly n s - Real.exp (-s)) s := by
        intro s _
        have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        have h2 := expNegPoly_hasDerivAt n s
        convert h1.sub h2 using 1
        ring
      have hcont : Continuous (fun s : ℝ => expNegPoly n s - Real.exp (-s)) := by
        unfold expNegPoly
        fun_prop
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
      have hzero : Real.exp (-(0 : ℝ)) - expNegPoly (n + 1) 0 = 0 := by
        unfold expNegPoly
        rw [Finset.sum_range_succ']
        simp
      linarith
    constructor
    · intro hev
      have hodd : Odd n := by
        have h := Nat.even_add_one.mp hev
        rwa [Nat.not_even_iff_odd] at h
      have hge : 0 ≤ ∫ s in (0 : ℝ)..u, (Real.exp (-s) - expNegPoly n s) := by
        apply intervalIntegral.integral_nonneg hu
        intro s hs
        linarith [(ih hs.1).2 hodd]
      have hneg : ∫ s in (0 : ℝ)..u, (expNegPoly n s - Real.exp (-s)) =
          -(∫ s in (0 : ℝ)..u, (Real.exp (-s) - expNegPoly n s)) := by
        rw [← intervalIntegral.integral_neg]
        congr 1; ext s; ring
      linarith [hftc u hu]
    · intro hodd
      have hev : Even n := by
        have h := Nat.odd_add_one.mp hodd
        rwa [Nat.not_odd_iff_even] at h
      have hge : 0 ≤ ∫ s in (0 : ℝ)..u, (expNegPoly n s - Real.exp (-s)) := by
        apply intervalIntegral.integral_nonneg hu
        intro s hs
        linarith [(ih hs.1).1 hev]
      linarith [hftc u hu]

private noncomputable def erfPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1))

private lemma integral_expNegPoly_half_sq (n : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, expNegPoly n (t ^ 2 / 2) = erfPoly n x := by
  induction n with
  | zero =>
    unfold expNegPoly erfPoly
    rw [show 0 + 1 = 1 by rfl, Finset.sum_range_one]
    simp [intervalIntegral.integral_const]
  | succ n ih =>
    have hsplit_l : (fun t : ℝ => expNegPoly (n + 1) (t ^ 2 / 2)) =
        fun t : ℝ => expNegPoly n (t ^ 2 / 2) +
          (-1 : ℝ) ^ (n + 1) * (t ^ 2 / 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      ext t
      unfold expNegPoly
      rw [Finset.sum_range_succ]
    have hcont1 : Continuous (fun t : ℝ => expNegPoly n (t ^ 2 / 2)) := by
      unfold expNegPoly; fun_prop
    have hcont2 : Continuous (fun t : ℝ =>
        (-1 : ℝ) ^ (n + 1) * (t ^ 2 / 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
      fun_prop
    rw [hsplit_l,
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 x) (hcont2.intervalIntegrable 0 x),
      ih]
    have hrew : (fun t : ℝ =>
        (-1 : ℝ) ^ (n + 1) * (t ^ 2 / 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) =
        fun t : ℝ =>
          ((-1 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ))) *
            t ^ (2 * (n + 1)) := by
      ext t
      rw [div_pow, ← pow_mul]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero (2 * (n + 1))), sub_zero]
    rw [show erfPoly (n + 1) x = erfPoly n x +
        (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) /
          ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1)) from by
      unfold erfPoly
      exact Finset.sum_range_succ _ (n + 1)]
    congr 1
    push_cast
    field_simp

private lemma alpha_bounds :
    let α : ℝ := 1 - cdf (gaussianReal 0 1) (49 / 25)
    24 / 1000 < α ∧ α < 26 / 1000 := by
  dsimp only
  rw [one_sub_cdf_01_eq_tail (by norm_num : (0 : ℝ) ≤ 49 / 25)]
  have hpoly_cont : ∀ n : ℕ, Continuous (fun t : ℝ => expNegPoly n (t ^ 2 / 2)) := by
    intro n; unfold expNegPoly; fun_prop
  have hlow_int : erfPoly 9 (49 / 25) ≤
      ∫ t in (0 : ℝ)..(49 / 25), Real.exp (-(t ^ 2) / 2) := by
    rw [← integral_expNegPoly_half_sq 9 (49 / 25)]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (hpoly_cont 9).intervalIntegrable 0 (49 / 25)
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t ^ 2) / 2)).intervalIntegrable 0 (49 / 25)
    · intro t _
      have hu : 0 ≤ t ^ 2 / 2 := by positivity
      have h := (expNeg_bounds_nat 9 hu).2 (by decide)
      simpa [neg_div] using h
  have hhigh_int : ∫ t in (0 : ℝ)..(49 / 25), Real.exp (-(t ^ 2) / 2) ≤
      erfPoly 10 (49 / 25) := by
    rw [← integral_expNegPoly_half_sq 10 (49 / 25)]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t ^ 2) / 2)).intervalIntegrable 0 (49 / 25)
    · exact (hpoly_cont 10).intervalIntegrable 0 (49 / 25)
    · intro t _
      have hu : 0 ≤ t ^ 2 / 2 := by positivity
      have h := (expNeg_bounds_nat 10 hu).1 (by decide)
      simpa [neg_div] using h
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hs_lo : (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hs_hi : Real.sqrt (2 * Real.pi) < (2.5067 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have hs_pos : 0 < Real.sqrt (2 * Real.pi) := lt_trans (by norm_num) hs_lo
  have hinv_lo : (1 / 2.5067 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ hs_pos hs_hi
  have hinv_hi : (Real.sqrt (2 * Real.pi))⁻¹ < (1 / 2.5065 : ℝ) := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hs_lo
  have hpoly_lo : (1.1905 : ℝ) < erfPoly 9 (49 / 25) := by
    unfold erfPoly
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpoly_hi : erfPoly 10 (49 / 25) < (1.1909 : ℝ) := by
    unfold erfPoly
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hprod_lo : (1 / 2.5067 : ℝ) * 1.1905 <
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(49 / 25), Real.exp (-(t ^ 2) / 2) := by
    have h1 : (1.1905 : ℝ) < ∫ t in (0 : ℝ)..(49 / 25), Real.exp (-(t ^ 2) / 2) :=
      lt_of_lt_of_le hpoly_lo hlow_int
    exact mul_lt_mul'' hinv_lo h1 (by norm_num) (by norm_num)
  have hprod_hi :
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(49 / 25), Real.exp (-(t ^ 2) / 2) <
        (1 / 2.5065 : ℝ) * 1.1909 := by
    have h1 : ∫ t in (0 : ℝ)..(49 / 25), Real.exp (-(t ^ 2) / 2) < (1.1909 : ℝ) :=
      lt_of_le_of_lt hhigh_int hpoly_hi
    exact mul_lt_mul'' hinv_hi h1 (inv_pos.mpr hs_pos).le (by linarith)
  constructor <;> linarith [show (1 / 2.5067 : ℝ) * 1.1905 > (0.474 : ℝ) by norm_num,
    show (1 / 2.5065 : ℝ) * 1.1909 < (0.476 : ℝ) by norm_num]

private lemma thresh_eq : (849 / 10 - 80) / (5 / Real.sqrt 4) = (49 / 25 : ℝ) := by
  have h2 : Real.sqrt 4 = 2 := by norm_num
  rw [h2]
  norm_num

theorem p1_5 : p1_5_stmt := by
  have hbounds := alpha_bounds
  dsimp only at hbounds
  refine ⟨thresh_eq, ?_, ?_, hbounds, ?_, ?_, ?_⟩
  · intro Ω _ P _ X hLaw hIndep
    let v : NNReal := (25 : NNReal) / 4
    have hvpos : 0 < v := by norm_num [v]
    have hvne : v ≠ 0 := hvpos.ne'
    have hYlaw : HasLaw (fun ω : Ω => sampleMean15 X ω) (gaussianReal 80 v) P := by
      simpa [v] using scale_sampleMean_law 80 X hLaw hIndep
    unfold rejectProb15
    rw [hYlaw.measureReal_eq measurableSet_Ici]
    change (gaussianReal 80 v).real (Set.Ici (849 / 10 : ℝ)) = _
    rw [law_real_Ici_eq_one_sub_cdf hvne, cdf_gaussianReal_eq_standard hvpos,
      sqrt_25_div_4, thresh_eq]
  · intro μ hμ Ω _ P _ X hLaw hIndep
    let v : NNReal := (25 : NNReal) / 4
    have hvpos : 0 < v := by norm_num [v]
    have hvne : v ≠ 0 := hvpos.ne'
    have hYlaw : HasLaw (fun ω : Ω => sampleMean15 X ω) (gaussianReal μ v) P := by
      simpa [v] using scale_sampleMean_law μ X hLaw hIndep
    unfold rejectProb15
    rw [hYlaw.measureReal_eq measurableSet_Ici]
    change (gaussianReal μ v).real (Set.Ici (849 / 10 : ℝ)) ≤ _
    rw [law_real_Ici_eq_one_sub_cdf hvne, cdf_gaussianReal_eq_standard hvpos,
      sqrt_25_div_4, ← thresh_eq]
    have harg : (849 / 10 - 80) / (5 / Real.sqrt 4) ≤
        (849 / 10 - μ) / (5 / Real.sqrt 4) := by
      refine div_le_div_of_nonneg_right ?_ ?_
      · linarith
      · have h2 : Real.sqrt 4 = 2 := by norm_num
        rw [h2]
        norm_num
    have hmono := monotone_cdf (gaussianReal 0 1) harg
    linarith
  · rw [abs_lt, abs_of_pos (by linarith [hbounds.1])]
    constructor <;> linarith [hbounds.1, hbounds.2]
  · rw [abs_lt, abs_of_neg (by linarith [hbounds.2])]
    constructor <;> linarith [hbounds.1, hbounds.2]
  · rw [abs_lt, abs_of_neg (by linarith [hbounds.2])]
    constructor <;> linarith [hbounds.1, hbounds.2]

end

end awesome_exams.ma212.final.y2023_spring.p1_5
