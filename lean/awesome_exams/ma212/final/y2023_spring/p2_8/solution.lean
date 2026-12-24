module

public import awesome_exams.ma212.final.y2023_spring.p2_8.statement
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace awesome_exams.ma212.final.y2023_spring.p2_8

public section

private lemma integral_withDensity_real_toComplex (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) (g : ℝ → ℂ) :
    ∫ x : ℝ, g x ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      ∫ x : ℝ, (f x : ℂ) * g x := by
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have htoReal : ∀ x : ℝ, (ENNReal.ofReal (f x)).toReal = f x :=
      fun x => ENNReal.toReal_ofReal (hf x)
    simp_rw [htoReal, Complex.real_smul]
  · exact Measurable.ennreal_ofReal hfm
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private lemma gaussianReal01_eq :
    gaussianReal 0 1 = volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
  rfl

private lemma gaussianPDFReal01_eq (x : ℝ) :
    gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]

private lemma integral_cexp_sq_gaussianReal (t : ℝ) :
    (∫ x : ℝ, cexp ((x ^ 2 : ℝ) * (t : ℂ) * I) ∂(gaussianReal 0 1)) ^ 2 =
      1 / (1 - 2 * (t : ℂ) * I) := by
  let b : ℂ := 1 / 2 - (t : ℂ) * I
  have hb : 0 < b.re := by simp [b]
  have hbne : b ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [b] at this
  have hmeas : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal 0 1
  have hnonneg : ∀ x : ℝ, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  have hstep : ∫ x : ℝ, cexp ((x ^ 2 : ℝ) * (t : ℂ) * I) ∂(gaussianReal 0 1) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ x : ℝ, cexp (-b * (x : ℂ) ^ 2) := by
    rw [gaussianReal01_eq,
      integral_withDensity_real_toComplex (gaussianPDFReal 0 1) hnonneg hmeas
        (fun x : ℝ => cexp ((x ^ 2 : ℝ) * (t : ℂ) * I))]
    have hfun : (fun x : ℝ => (gaussianPDFReal 0 1 x : ℂ) *
        cexp ((x ^ 2 : ℝ) * (t : ℂ) * I)) =
        fun x : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * cexp (-b * (x : ℂ) ^ 2) := by
      ext x
      rw [gaussianPDFReal01_eq x, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
      rw [mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [b]
      push_cast
      ring_nf
    rw [hfun, integral_const_mul]
  rw [hstep]
  have hsq_int := integral_gaussian_sq_complex hb
  have hc2 : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) ^ 2 = ((2 * Real.pi)⁻¹ : ℝ) := by
    have hs : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := by
      exact Real.sq_sqrt (by positivity)
    rw [inv_pow, ← Complex.ofReal_pow, hs, ← Complex.ofReal_inv]
  calc (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x : ℝ, cexp (-b * (x : ℂ) ^ 2)) ^ 2
      = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) ^ 2 *
          (∫ x : ℝ, cexp (-b * (x : ℂ) ^ 2)) ^ 2 := by ring
    _ = ((2 * Real.pi)⁻¹ : ℝ) * (Real.pi / b) := by rw [hc2, hsq_int]
    _ = 1 / (1 - 2 * (t : ℂ) * I) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
        have h2b : 1 - 2 * (t : ℂ) * I = 2 * b := by simp [b]; ring
        rw [h2b]
        field_simp [Real.pi_ne_zero, hbne]

private lemma gammaPDFReal_one_half (x : ℝ) :
    gammaPDFReal 1 (1 / 2 : ℝ) x =
      if 0 ≤ x then (1 / 2 : ℝ) * Real.exp (-(1 / 2 * x)) else 0 := by
  unfold gammaPDFReal
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx]
    simp [Real.Gamma_one]
  · rw [ite_eq_right hx, ite_eq_right hx]

set_option linter.flexible false in
private lemma charFun_chiSquare2Measure28 (t : ℝ) :
    charFun chiSquare2Measure28 t = 1 / (1 - 2 * (t : ℂ) * I) := by
  let b : ℂ := 1 / 2 - (t : ℂ) * I
  have hb : (-b).re < 0 := by simp [b]
  have hbne : b ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [b] at this
  have hnonneg : ∀ x : ℝ, 0 ≤ gammaPDFReal 1 (1 / 2 : ℝ) x :=
    fun x => gammaPDFReal_nonneg zero_lt_one (by norm_num) x
  have hmeas : Measurable (gammaPDFReal 1 (1 / 2 : ℝ)) := measurable_gammaPDFReal 1 (1 / 2)
  rw [charFun_apply]
  simp only [RCLike.inner_apply, Complex.ofReal_mul, starRingEnd_apply]
  unfold chiSquare2Measure28 gammaMeasure
  rw [show gammaPDF (1 : ℝ) (1 / 2) =
      fun x : ℝ => ENNReal.ofReal (gammaPDFReal 1 (1 / 2) x) from rfl]
  change ∫ x : ℝ, cexp ((t : ℂ) * (x : ℂ) * I) ∂
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (gammaPDFReal 1 (1 / 2) x))) = _
  rw [integral_withDensity_real_toComplex (gammaPDFReal 1 (1 / 2)) hnonneg hmeas
    (fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I))]
  have hfun : (fun x : ℝ => (gammaPDFReal 1 (1 / 2) x : ℂ) *
      cexp ((t : ℂ) * (x : ℂ) * I)) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ => (1 / 2 : ℂ) * cexp ((-b) * (x : ℂ))) := by
    ext x
    rw [gammaPDFReal_one_half x]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem hx]
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      rw [show (((1 : ℝ) / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
      rw [mul_assoc, ← Complex.exp_add]
      have harg : ↑(-(1 / 2 * x)) + ↑t * ↑x * I = (-b) * ↑x := by
        simp only [b]
        push_cast
        ring
      rw [harg]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx, Complex.ofReal_zero, zero_mul]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_complex_Ioi hb 0]
  simp
  have h2b : (1 - 2 * (t : ℂ) * I) = 2 * b := by simp [b]; ring
  rw [h2b]
  field_simp [hbne]

private instance chiSquare2Measure28_prob : IsProbabilityMeasure chiSquare2Measure28 := by
  unfold chiSquare2Measure28
  exact isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

private lemma charFun_V {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 6 → Ω → ℝ)
    (hLaw : ∀ i : Fin 6, HasLaw (X i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun X P) (t : ℝ) :
    charFun (P.map (fun ω : Ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2)) t =
      1 / (1 - 2 * (t : ℂ) * I) := by
  have h45 : IndepFun (X 4) (X 5) P := hIndep.indepFun (i := (4 : Fin 6)) (j := 5) (by decide)
  have hpair : HasLaw (fun ω : Ω => (X 4 ω, X 5 ω))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hLaw 4) (hLaw 5)).mp h45
  have hV : AEMeasurable (fun ω : Ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2) P := by
    have h4 := (hLaw 4).aemeasurable
    have h5 := (hLaw 5).aemeasurable
    exact (h4.pow_const 2).add (h5.pow_const 2)
  rw [charFun_apply]
  simp only [RCLike.inner_apply, Complex.ofReal_mul, starRingEnd_apply, star_trivial]
  rw [integral_map hV (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => cexp ((↑t : ℂ) * (↑x : ℂ) * I))
    (P.map (fun ω : Ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2)))]
  rw [show (fun ω : Ω => cexp ((↑t : ℂ) * ↑((X 4 ω) ^ 2 + (X 5 ω) ^ 2) * I)) =
      (fun ω : Ω => cexp ((((X 4 ω) ^ 2 + (X 5 ω) ^ 2 : ℝ) : ℂ) * (t : ℂ) * I)) by
    ext ω
    congr 1
    ring]
  rw [show (fun ω : Ω => cexp ((((X 4 ω) ^ 2 + (X 5 ω) ^ 2 : ℝ) : ℂ) * (t : ℂ) * I)) =
      (fun p : ℝ × ℝ => cexp (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) * (t : ℂ) * I)) ∘
        (fun ω : Ω => (X 4 ω, X 5 ω)) by ext ω; rfl]
  rw [hpair.integral_comp (f := fun p : ℝ × ℝ =>
    cexp (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) * (t : ℂ) * I)) ?_]
  · have hprod_fun : (fun p : ℝ × ℝ => cexp (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) * (t : ℂ) * I)) =
        fun p : ℝ × ℝ => cexp (((p.1 ^ 2 : ℝ) : ℂ) * (t : ℂ) * I) *
          cexp (((p.2 ^ 2 : ℝ) : ℂ) * (t : ℂ) * I) := by
      ext p
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
    rw [hprod_fun, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ => cexp (((x ^ 2 : ℝ) : ℂ) * (t : ℂ) * I))
      (fun y : ℝ => cexp (((y ^ 2 : ℝ) : ℂ) * (t : ℂ) * I))]
    rw [← sq]
    convert integral_cexp_sq_gaussianReal t using 1
  · exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
      cexp (((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) * (t : ℂ) * I)).aestronglyMeasurable

private lemma hasLaw_V {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 6 → Ω → ℝ)
    (hLaw : ∀ i : Fin 6, HasLaw (X i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun X P) :
    HasLaw (fun ω : Ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2) chiSquare2Measure28 P := by
  have hmeas : AEMeasurable (fun ω : Ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2) P := by
    have h4 := (hLaw 4).aemeasurable
    have h5 := (hLaw 5).aemeasurable
    exact (h4.pow_const 2).add (h5.pow_const 2)
  refine ⟨hmeas, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_V P X hLaw hIndep t, charFun_chiSquare2Measure28 t]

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

private lemma hasLaw_Z {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 6 → Ω → ℝ)
    (hLaw : ∀ i : Fin 6, HasLaw (X i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun X P) :
    HasLaw (fun ω : Ω => (X 0 ω + X 1 ω + X 2 ω + X 3 ω) / 2)
      (gaussianReal 0 1) P := by
  let emb : Fin 4 → Fin 6 := fun i => ⟨i.val, by omega⟩
  let Y : Fin 4 → Ω → ℝ := fun i ω => X (emb i) ω
  have hLawY : ∀ i : Fin 4, HasLaw (Y i) (gaussianReal 0 1) P := fun i => hLaw (emb i)
  have hIndepY : iIndepFun Y P := by
    refine hIndep.precomp (g := emb) ?_
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin 6 => x.val) h)
  have hsum := hasLaw_sum_gaussian Y 0 1 hLawY hIndepY
  have hsum4 : HasLaw (fun ω : Ω => ∑ i : Fin 4, Y i ω) (gaussianReal 0 4) P := by
    simpa using hsum
  have hsum_fun : (fun ω : Ω => ∑ i : Fin 4, Y i ω) =
      fun ω : Ω => X 0 ω + X 1 ω + X 2 ω + X 3 ω := by
    ext ω
    rw [Fin.sum_univ_four]
    simp [Y, emb]
  rw [hsum_fun] at hsum4
  have hdiv := gaussianReal_div_const (P := P)
    (X := fun ω : Ω => X 0 ω + X 1 ω + X 2 ω + X 3 ω) hsum4 (2 : ℝ)
  convert hdiv using 1
  rw [gaussianReal_ext_iff]
  constructor
  · norm_num
  · apply NNReal.coe_injective
    norm_num [NNReal.coe_div, NNReal.coe_mk]

private lemma indep_Z_V {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 6 → Ω → ℝ)
    (hLaw : ∀ i : Fin 6, HasLaw (X i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun X P) :
    IndepFun (fun ω : Ω => (X 0 ω + X 1 ω + X 2 ω + X 3 ω) / 2)
      (fun ω : Ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2) P := by
  let S : Finset (Fin 6) := {0, 1, 2, 3}
  let T : Finset (Fin 6) := {4, 5}
  let tupleS : Ω → (S → ℝ) := fun a i => X i a
  let tupleT : Ω → (T → ℝ) := fun a i => X i a
  have hblock : IndepFun tupleS tupleT P :=
    hIndep.indepFun_finset₀ S T (by decide) (fun i => (hLaw i).aemeasurable)
  let φ : (S → ℝ) → ℝ := fun f =>
    (f ⟨0, by simp [S]⟩ + f ⟨1, by simp [S]⟩ +
      f ⟨2, by simp [S]⟩ + f ⟨3, by simp [S]⟩) / 2
  let ψ : (T → ℝ) → ℝ := fun g =>
    (g ⟨4, by simp [T]⟩) ^ 2 + (g ⟨5, by simp [T]⟩) ^ 2
  have hφ : Measurable φ := by
    dsimp only [φ]
    fun_prop
  have hψ : Measurable ψ := by
    dsimp only [ψ]
    fun_prop
  have hcomp : IndepFun (φ ∘ tupleS) (ψ ∘ tupleT) P :=
    hblock.comp hφ hψ
  have hleft : φ ∘ tupleS = fun ω : Ω => (X 0 ω + X 1 ω + X 2 ω + X 3 ω) / 2 := by
    ext ω
    simp [φ, tupleS, S]
  have hright : ψ ∘ tupleT = fun ω : Ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2 := by
    ext ω
    simp [ψ, tupleT, T]
  rwa [hleft, hright] at hcomp

private lemma ratio_ident (z v : ℝ) (hv : 0 ≤ v) :
    (Real.sqrt 2 / 2) * (2 * z) / Real.sqrt v =
      z / Real.sqrt (v / 2) := by
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := hs2pos.ne'
  rw [Real.sqrt_div hv 2]
  by_cases hsq : Real.sqrt v = 0
  · simp [hsq]
  · have hsqdiv : Real.sqrt v / Real.sqrt 2 ≠ 0 := div_ne_zero hsq hs2ne
    field_simp [hsq, hs2ne, hsqdiv]

theorem p2_8 : p2_8_stmt := by
  intro Ω _ P _ X hLaw hIndep
  let Zfun : Ω → ℝ := fun ω => (X 0 ω + X 1 ω + X 2 ω + X 3 ω) / 2
  let Vfun : Ω → ℝ := fun ω => (X 4 ω) ^ 2 + (X 5 ω) ^ 2
  have hZ : HasLaw Zfun (gaussianReal 0 1) P := by
    simpa only [Zfun] using hasLaw_Z P X hLaw hIndep
  have hV : HasLaw Vfun chiSquare2Measure28 P := by
    simpa only [Vfun] using hasLaw_V P X hLaw hIndep
  have hZV : IndepFun Zfun Vfun P := by
    simpa only [Zfun, Vfun] using indep_Z_V P X hLaw hIndep
  have hpair : HasLaw (fun ω : Ω => (Zfun ω, Vfun ω))
      ((gaussianReal 0 1).prod chiSquare2Measure28) P :=
    (indepFun_iff_hasLaw_prodMk_prod hZ hV).mp hZV
  let g : ℝ × ℝ → ℝ := fun p => p.1 / Real.sqrt (p.2 / 2)
  have hTlaw : HasLaw g studentT2Measure28
      ((gaussianReal 0 1).prod chiSquare2Measure28) := by
    refine ⟨?_, ?_⟩
    · exact (by fun_prop : Measurable g).aemeasurable
    · unfold studentT2Measure28
      rfl
  have hstat_eq : studentStat28 (Real.sqrt 2 / 2) X =
      fun ω : Ω => g (Zfun ω, Vfun ω) := by
    ext ω
    unfold studentStat28
    dsimp only [g, Zfun, Vfun]
    have hv : 0 ≤ (X 4 ω) ^ 2 + (X 5 ω) ^ 2 := by positivity
    have hri := ratio_ident ((X 0 ω + X 1 ω + X 2 ω + X 3 ω) / 2)
      ((X 4 ω) ^ 2 + (X 5 ω) ^ 2) hv
    have h2 : 2 * ((X 0 ω + X 1 ω + X 2 ω + X 3 ω) / 2) =
        X 0 ω + X 1 ω + X 2 ω + X 3 ω := by ring
    rw [h2] at hri
    exact hri
  rw [hstat_eq]
  simpa only [Function.comp_def] using hTlaw.comp hpair

end

end awesome_exams.ma212.final.y2023_spring.p2_8
