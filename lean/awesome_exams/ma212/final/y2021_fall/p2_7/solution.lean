module

public import awesome_exams.ma212.final.y2021_fall.p2_7.statement
import Mathlib.Tactic.Lemma
import Mathlib.Topology.UniformSpace.Uniformizable
import awesome_exams.ma212.final.y2021_fall.p1_5.solution
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2021_fall.p2_7

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology NNReal ENNReal

public section

private noncomputable def phiReal (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x^2)/2)

private noncomputable def phiENN (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (phiReal x)

private lemma phiReal_nonneg (x : ℝ) : 0 ≤ phiReal x := by
  unfold phiReal
  positivity

private lemma measurable_phiENN : Measurable phiENN := by
  unfold phiENN phiReal
  fun_prop

private lemma lintegral_map_addHaar_smul_real {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ u, F (a * u) ∂(volume : Measure ℝ) =
      ENNReal.ofReal a⁻¹ * ∫⁻ u, F u ∂(volume : Measure ℝ) := by
  have hmeas : Measurable (fun r : ℝ => a * r) := by fun_prop
  have hmap := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) (E := ℝ) (r := a) ha.ne'
  have hmap' : Measure.map (fun r : ℝ => a * r) (volume : Measure ℝ) =
      ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    have hmap0 : Measure.map (fun r : ℝ => a • r) (volume : Measure ℝ) =
        ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
      simpa [Module.finrank_self, Real.rpow_one, abs_inv, abs_of_pos ha] using hmap
    simpa [smul_eq_mul] using hmap0
  have h := lintegral_map (μ := volume) (f := F) hF hmeas
  rw [hmap'] at h
  rw [lintegral_smul_measure] at h
  simpa [smul_eq_mul] using h.symm

private lemma scaling_phi (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ u, g (u / a) * phiENN u ∂(volume : Measure ℝ)) =
      ENNReal.ofReal a * (∫⁻ r, g r * phiENN (a * r) ∂(volume : Measure ℝ)) := by
  let F : ℝ → ℝ≥0∞ := fun u => phiENN u * g (u / a)
  have hF : Measurable F := by
    apply Measurable.mul
    · exact measurable_phiENN
    · exact hg.comp (by fun_prop : Measurable fun u : ℝ => u / a)
  have h := lintegral_map_addHaar_smul_real ha F hF
  -- h : ∫ u, F (a*u) = ofReal a⁻¹ * ∫ u,F u
  have hFcomp : (fun u : ℝ => F (a * u)) = fun r => g r * phiENN (a * r) := by
    funext r
    dsimp [F]
    rw [mul_div_cancel_left₀ r ha.ne', mul_comm]
  rw [hFcomp] at h
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hatop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : ENNReal.ofReal a⁻¹ = (ENNReal.ofReal a)⁻¹ := ENNReal.ofReal_inv_of_pos ha
  rw [hinv] at h
  -- multiply both sides by ofReal a
  have hmul := congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal a * x) h
  rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul] at hmul
  simpa [F, mul_comm] using hmul.symm


private lemma gammaPDFReal_pos_support_eq (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (x : ℝ) (hx : 0 < x) :
    gammaPDFReal a r x = r^a / Real.Gamma a * x^(a-1) * Real.exp (-(r*x)) := by
  unfold gammaPDFReal
  rw [if_pos hx.le]

private noncomputable def innerPDFReal (r s : ℝ) : ℝ :=
  gammaPDFReal 5 (1/2) s * Real.sqrt (s / 10) * phiReal (Real.sqrt (s / 10) * r)

private lemma rpow_s_four_mul_sqrt (s : ℝ) (hs : 0 < s) :
    s^4 * Real.sqrt s = s ^ ((9:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow]
  have h4 : s^4 = s ^ (4:ℝ) := (Real.rpow_natCast s 4).symm
  rw [h4, ← Real.rpow_add hs]
  congr 1
  norm_num

private lemma innerPDFReal_formula (r : ℝ) (s : ℝ) (hs : 0 < s) :
    innerPDFReal r s =
      ((1/2:ℝ) ^ (5:ℝ) / Real.Gamma 5) * (1 / Real.sqrt 10) *
        (1 / Real.sqrt (2 * Real.pi)) * (s ^ ((9:ℝ)/2) * Real.exp (-(((10 + r^2)/20) * s))) := by
  unfold innerPDFReal phiReal
  rw [gammaPDFReal_pos_support_eq 5 (1/2) (by norm_num) (by norm_num) s hs]
  have hsqrt : Real.sqrt (s / 10) = Real.sqrt s / Real.sqrt 10 :=
    Real.sqrt_div hs.le 10
  have hsqrt_sq : (Real.sqrt (s / 10) * r)^2 = s * r^2 / 10 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsqrt_sq, hsqrt]
  have h5 : ((5:ℝ) - 1) = (4:ℝ) := by norm_num
  rw [h5]
  have hs4 : s ^ (4:ℝ) = s^4 := Real.rpow_natCast s 4
  rw [hs4]
  have hexp : Real.exp (-((1/2:ℝ) * s)) * Real.exp (-(s * r^2 / 10) / 2) =
      Real.exp (-(((10 + r^2)/20) * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (1/2:ℝ) ^ (5:ℝ) / Real.Gamma 5 * s^4 * Real.exp (-((1/2:ℝ) * s)) *
        (Real.sqrt s / Real.sqrt 10) *
        (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(s * r^2 / 10) / 2))
        = ((1/2:ℝ) ^ (5:ℝ) / Real.Gamma 5) * (1 / Real.sqrt 10) *
            (1 / Real.sqrt (2 * Real.pi)) * ((s^4 * Real.sqrt s) *
            (Real.exp (-((1/2:ℝ) * s)) * Real.exp (-(s * r^2 / 10) / 2))) := by ring
    _ = ((1/2:ℝ) ^ (5:ℝ) / Real.Gamma 5) * (1 / Real.sqrt 10) *
            (1 / Real.sqrt (2 * Real.pi)) *
            (s ^ ((9:ℝ)/2) * Real.exp (-(((10 + r^2)/20) * s))) := by
        rw [rpow_s_four_mul_sqrt s hs, hexp]

private lemma innerPDFReal_integrableOn (r : ℝ) :
    IntegrableOn (innerPDFReal r) (Set.Ioi (0:ℝ)) (volume : Measure ℝ) := by
  let C0 : ℝ := ((1/2:ℝ) ^ (5:ℝ) / Real.Gamma 5) * (1 / Real.sqrt 10) *
    (1 / Real.sqrt (2 * Real.pi))
  let b : ℝ := (10 + r^2)/20
  have hb : 0 < b := by dsimp [b]; positivity
  have hbase : IntegrableOn (fun s : ℝ => s ^ ((9:ℝ)/2) * Real.exp (-(b * s)))
      (Set.Ioi (0:ℝ)) (volume : Measure ℝ) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := ((9:ℝ)/2)) (b := b)
      (by norm_num : (-1:ℝ) < (9:ℝ)/2) one_pos hb
    simpa [Real.rpow_one] using h
  have hmul : IntegrableOn (fun s : ℝ => C0 * (s ^ ((9:ℝ)/2) * Real.exp (-(b * s))))
      (Set.Ioi (0:ℝ)) (volume : Measure ℝ) := hbase.const_mul C0
  refine hmul.congr_fun ?_ measurableSet_Ioi
  intro s hs
  dsimp only
  rw [innerPDFReal_formula r s hs]

private lemma core_const (r : ℝ) :
    (1/2:ℝ) ^ (5:ℝ) * (1 / Real.sqrt 10) * (1 / Real.sqrt (2 * Real.pi)) *
      (1 / ((10 + r^2)/20)) ^ ((11:ℝ)/2) =
    (1 / Real.sqrt (10 * Real.pi)) * ((10 + r^2)/10) ^ (-((11:ℝ)/2)) := by
  let D : ℝ := 10 + r^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hDne : D ≠ 0 := hD.ne'
  -- transform LHS power
  have hLpow : (1 / (D/20)) ^ ((11:ℝ)/2) = (20:ℝ)^((11:ℝ)/2) * D^(-((11:ℝ)/2)) := by
    have hdiv : 1 / (D/20) = (D/20)⁻¹ := one_div _
    rw [hdiv, Real.inv_rpow (by positivity : (0:ℝ) ≤ D/20), Real.div_rpow hD.le (by norm_num) ((11:ℝ)/2)]
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hD.le ((11:ℝ)/2)]
  have hRpow : (D/10) ^ (-((11:ℝ)/2)) = (10:ℝ)^((11:ℝ)/2) * D^(-((11:ℝ)/2)) := by
    rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ D/10) ((11:ℝ)/2)]
    rw [Real.div_rpow hD.le (by norm_num) ((11:ℝ)/2)]
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hD.le ((11:ℝ)/2)]
  rw [show ((10 + r^2)/20) = D/20 by dsimp [D]]
  rw [show ((10 + r^2)/10) = D/10 by dsimp [D]]
  rw [hLpow, hRpow]
  have hDneg_ne : D^(-((11:ℝ)/2)) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hconst : (1/2:ℝ)^ (5:ℝ) * (1 / Real.sqrt 10) * (1 / Real.sqrt (2 * Real.pi)) * 20^((11:ℝ)/2) =
      (1 / Real.sqrt (10 * Real.pi)) * 10^((11:ℝ)/2) := by
    -- compute 20^(11/2), 10^(11/2)
    have h20 : (20:ℝ)^((11:ℝ)/2) = (20:ℝ)^5 * Real.sqrt 20 := by
      have hs : (11:ℝ)/2 = (5:ℝ)+1/2 := by norm_num
      rw [hs, Real.rpow_add (by norm_num : (0:ℝ)<20)]
      have hp : (20:ℝ)^(5:ℝ) = (20:ℝ)^5 := by
        rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [hp, ← Real.sqrt_eq_rpow]
    have h10 : (10:ℝ)^((11:ℝ)/2) = (10:ℝ)^5 * Real.sqrt 10 := by
      have hs : (11:ℝ)/2 = (5:ℝ)+1/2 := by norm_num
      rw [hs, Real.rpow_add (by norm_num : (0:ℝ)<10)]
      have hp : (10:ℝ)^(5:ℝ) = (10:ℝ)^5 := by
        rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [hp, ← Real.sqrt_eq_rpow]
    rw [h20, h10]
    -- simplify sqrt10*sqrt(2pi)
    have hsqrt10pi : Real.sqrt (10 * Real.pi) = Real.sqrt 10 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    rw [hsqrt10pi]
    have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    rw [hsqrt2pi]
    have hsqrt20 : Real.sqrt 20 = Real.sqrt 10 * Real.sqrt 2 := by
      rw [show (20:ℝ) = 10 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [hsqrt20]
    have hhalf : (1/2:ℝ)^(5:ℝ) = (1:ℝ)/32 := by
      rw [show (((1:ℝ)/2) = (2:ℝ)⁻¹) by norm_num, Real.inv_rpow (by norm_num) (5:ℝ)]
      norm_num
    rw [hhalf]
    have hs10 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<10)
    have hs2 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
    have hspi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp [hs10.ne', hs2.ne', hspi.ne']
    ring
  calc
    (1/2:ℝ)^(5:ℝ) * (1/√10) * (1/√(2*π)) * ((20)^((11:ℝ)/2) * D^(-((11:ℝ)/2)))
        = ((1/2:ℝ)^(5:ℝ) * (1/√10) * (1/√(2*π)) * (20)^((11:ℝ)/2)) * D^(-((11:ℝ)/2)) := by ring
    _ = ((1 / √(10*π)) * (10)^((11:ℝ)/2)) * D^(-((11:ℝ)/2)) := by rw [hconst]
    _ = (1/√(10*π)) * ((10)^((11:ℝ)/2) * D^(-((11:ℝ)/2))) := by ring


private lemma innerPDFReal_integral (r : ℝ) :
    (∫ s in Set.Ioi (0:ℝ), innerPDFReal r s ∂(volume : Measure ℝ)) =
      studentTPDFReal 10 r := by
  let C0 : ℝ := ((1/2:ℝ) ^ (5:ℝ) / Real.Gamma 5) * (1 / Real.sqrt 10) *
    (1 / Real.sqrt (2 * Real.pi))
  let b : ℝ := (10 + r^2)/20
  have hb : 0 < b := by dsimp [b]; positivity
  have hcongr : (∫ s in Set.Ioi (0:ℝ), innerPDFReal r s ∂(volume : Measure ℝ)) =
      ∫ s in Set.Ioi (0:ℝ), C0 * (s ^ ((9:ℝ)/2) * Real.exp (-(b * s))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    rw [innerPDFReal_formula r s hs]
  rw [hcongr]
  rw [integral_const_mul]
  have hexp : ((9:ℝ)/2 : ℝ) = (11:ℝ)/2 - 1 := by norm_num
  rw [hexp]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (11:ℝ)/2) (r := b) (by norm_num) hb]
  unfold studentTPDFReal
  have harg1 : ((10:ℝ) + 1)/2 = (11:ℝ)/2 := by norm_num
  have harg2 : (10:ℝ)/2 = (5:ℝ) := by norm_num
  have harg3 : -((10:ℝ) + 1)/2 = -((11:ℝ)/2) := by norm_num
  rw [harg1, harg2, harg3]
  -- now algebra
  dsimp [C0, b]
  -- need prove algebra
  rw [show 1 + r^2 / 10 = (10 + r^2)/10 by field_simp]
  have hr2_pos : 0 < 10 + r^2 := by positivity
  have hsqrt10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hGamma5_ne : Real.Gamma 5 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne' 
  have hGamma11_ne : Real.Gamma ((11:ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsq10 := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have hsq2pi := Real.sq_sqrt (show (0:ℝ) ≤ 2 * Real.pi by positivity)
  have hcore := core_const r
  have hG5 : Real.Gamma 5 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG11 : Real.Gamma ((11:ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs10pi : Real.sqrt (10 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    (1/2:ℝ) ^ (5:ℝ) / Real.Gamma 5 * (1 / Real.sqrt 10) *
        (1 / Real.sqrt (2 * Real.pi)) *
        ((1 / ((10 + r^2)/20)) ^ ((11:ℝ)/2) * Real.Gamma ((11:ℝ)/2))
        = ((1/2:ℝ) ^ (5:ℝ) * (1 / Real.sqrt 10) *
            (1 / Real.sqrt (2 * Real.pi)) *
            (1 / ((10 + r^2)/20)) ^ ((11:ℝ)/2)) *
          (Real.Gamma ((11:ℝ)/2) / Real.Gamma 5) := by
          field_simp [hG5]
    _ = ((1 / Real.sqrt (10 * Real.pi)) * ((10 + r^2)/10) ^ (-((11:ℝ)/2))) *
          (Real.Gamma ((11:ℝ)/2) / Real.Gamma 5) := by rw [hcore]
    _ = Real.Gamma ((11:ℝ)/2) / (Real.sqrt (10 * Real.pi) * Real.Gamma 5) *
          ((10 + r^2)/10) ^ (-((11:ℝ)/2)) := by
          field_simp [hG5, hs10pi]

private noncomputable def gammaENN10 (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaPDFReal 5 (1/2) s)

private lemma inner_lint_eq (r : ℝ) :
    (∫⁻ s in Set.Ioi (0:ℝ),
        gammaENN10 s * (ENNReal.ofReal (Real.sqrt (s / 10)) *
          phiENN (Real.sqrt (s / 10) * r)) ∂(volume : Measure ℝ)) =
      ENNReal.ofReal (studentTPDFReal 10 r) := by
  have hpoint : Set.EqOn
      (fun s : ℝ => gammaENN10 s * (ENNReal.ofReal (Real.sqrt (s / 10)) *
        phiENN (Real.sqrt (s / 10) * r)))
      (fun s : ℝ => ENNReal.ofReal (innerPDFReal r s)) (Set.Ioi (0:ℝ)) := by
    intro s hs
    dsimp only
    unfold gammaENN10 innerPDFReal phiENN phiReal
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg (s / 10))]
    rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by norm_num) (by norm_num) s)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint]
  have hint : Integrable (innerPDFReal r) (volume.restrict (Set.Ioi (0:ℝ))) :=
    innerPDFReal_integrableOn r
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] innerPDFReal r :=
    ae_of_all _ (fun s => mul_nonneg
      (mul_nonneg (gammaPDFReal_nonneg (by norm_num) (by norm_num) s) (Real.sqrt_nonneg _))
      (phiReal_nonneg _))
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [← hof]
  change ENNReal.ofReal (∫ s in Set.Ioi (0:ℝ), innerPDFReal r s ∂(volume : Measure ℝ)) =
    ENNReal.ofReal (studentTPDFReal 10 r)
  rw [innerPDFReal_integral r]


private noncomputable def ratioFun (p : ℝ × ℝ) : ℝ :=
  p.1 / Real.sqrt (p.2 / 10)

private lemma ratioFun_measurable : Measurable ratioFun := by
  unfold ratioFun
  fun_prop

private lemma gaussianReal_zero_one_eq_withDensity :
    gaussianReal 0 1 = volume.withDensity (fun x : ℝ => ENNReal.ofReal (phiReal x)) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1:NNReal) ≠ 0)]
  rw [show gaussianPDF 0 1 = (fun x : ℝ => ENNReal.ofReal (phiReal x)) from by
    funext x
    unfold gaussianPDF phiReal
    rw [gaussianPDFReal_def]
    norm_num]

private lemma chiSquare10_eq_withDensity :
    gammaMeasure 5 (1/2) = volume.withDensity gammaENN10 := by
  unfold gammaMeasure gammaENN10 gammaPDF
  rfl

private lemma chiSquare10_Iic_zero : gammaMeasure 5 (1/2) (Set.Iic (0:ℝ)) = 0 := by
  rw [chiSquare10_eq_withDensity]
  rw [withDensity_apply _ measurableSet_Iic]
  apply setLIntegral_eq_zero measurableSet_Iic
  intro s hs
  have hs0 : s ≤ 0 := Set.mem_Iic.mp hs
  unfold gammaENN10 gammaPDFReal
  by_cases h : 0 ≤ s
  · have hs_eq : s = 0 := le_antisymm hs0 h
    subst s
    have hpow : (0:ℝ) ^ ((5:ℝ) - 1) = 0 := by
      rw [show (5:ℝ) - 1 = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    simp [hpow]
  · simp [h]

private lemma lintegral_chiSquare10_eq_Ioi (H : ℝ → ℝ≥0∞) :
    (∫⁻ s : ℝ, H s ∂gammaMeasure 5 (1/2)) =
      ∫⁻ s in Set.Ioi (0:ℝ), H s ∂gammaMeasure 5 (1/2) := by
  have hsplit := lintegral_add_compl (μ := gammaMeasure 5 (1/2)) H
    (measurableSet_Iic (a := (0:ℝ)))
  have hleft : (∫⁻ s in Set.Iic (0:ℝ), H s ∂gammaMeasure 5 (1/2)) = 0 :=
    setLIntegral_measure_zero (Set.Iic (0:ℝ)) H chiSquare10_Iic_zero
  rw [Set.compl_Iic, hleft, zero_add] at hsplit
  exact hsplit.symm


private lemma main_stepA (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : ℝ × ℝ, g (ratioFun p) ∂((gaussianReal 0 1).prod (gammaMeasure 5 (1/2))))
      = ∫⁻ s : ℝ, (∫⁻ u : ℝ, g (u / Real.sqrt (s / 10)) * phiENN u
          ∂(volume : Measure ℝ)) ∂(gammaMeasure 5 (1/2)) := by
  haveI : IsProbabilityMeasure (gammaMeasure 5 (1/2)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hf : AEMeasurable (fun p : ℝ × ℝ => g (ratioFun p))
      ((gaussianReal 0 1).prod (gammaMeasure 5 (1/2))) :=
    (hg.comp ratioFun_measurable).aemeasurable
  rw [lintegral_prod_symm (fun p : ℝ × ℝ => g (ratioFun p)) hf]
  apply lintegral_congr
  intro s
  have hgfun : Measurable (fun u : ℝ => g (u / Real.sqrt (s / 10))) :=
    hg.comp (measurable_id.div_const _)
  have hinner : (∫⁻ u : ℝ, g (ratioFun (u, s)) ∂(gaussianReal 0 1)) =
      ∫⁻ u : ℝ, phiENN u * g (u / Real.sqrt (s / 10)) ∂(volume : Measure ℝ) := by
    rw [gaussianReal_zero_one_eq_withDensity]
    have hratio : (fun u : ℝ => g (ratioFun (u, s))) =
        fun u : ℝ => g (u / Real.sqrt (s / 10)) := by
      funext u
      simp [ratioFun]
    rw [hratio]
    change (∫⁻ u : ℝ, g (u / Real.sqrt (s / 10)) ∂(volume.withDensity phiENN)) = _
    rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ)
      (f := phiENN) measurable_phiENN hgfun]
    simp only [Pi.mul_apply]
  rw [hinner]
  apply lintegral_congr
  intro u
  rw [mul_comm]

private lemma measurable_gammaENN10 : Measurable gammaENN10 := by
  unfold gammaENN10
  exact (measurable_gammaPDFReal 5 (1/2)).ennreal_ofReal

private lemma main_stepB (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s : ℝ, (∫⁻ u : ℝ, g (u / Real.sqrt (s / 10)) * phiENN u
        ∂(volume : Measure ℝ)) ∂(gammaMeasure 5 (1/2)))
      = ∫⁻ s in Set.Ioi (0:ℝ), gammaENN10 s *
          (ENNReal.ofReal (Real.sqrt (s / 10)) *
            (∫⁻ r : ℝ, g r * phiENN (Real.sqrt (s / 10) * r)
              ∂(volume : Measure ℝ))) ∂(volume : Measure ℝ) := by
  rw [lintegral_chiSquare10_eq_Ioi
    (fun s : ℝ => ∫⁻ u : ℝ, g (u / Real.sqrt (s / 10)) * phiENN u ∂(volume : Measure ℝ))]
  have hsc : (∫⁻ s in Set.Ioi (0:ℝ),
        (∫⁻ u : ℝ, g (u / Real.sqrt (s / 10)) * phiENN u ∂(volume : Measure ℝ))
        ∂(gammaMeasure 5 (1/2)))
      = ∫⁻ s in Set.Ioi (0:ℝ),
          (ENNReal.ofReal (Real.sqrt (s / 10)) *
            (∫⁻ r : ℝ, g r * phiENN (Real.sqrt (s / 10) * r)
              ∂(volume : Measure ℝ))) ∂(gammaMeasure 5 (1/2)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    have hapos : 0 < Real.sqrt (s / 10) := Real.sqrt_pos.mpr (by positivity)
    exact scaling_phi (Real.sqrt (s / 10)) hapos g hg
  rw [hsc, chiSquare10_eq_withDensity]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
    (volume : Measure ℝ) measurable_gammaENN10
    (fun s : ℝ => ENNReal.ofReal (Real.sqrt (s / 10)) *
      (∫⁻ r : ℝ, g r * phiENN (Real.sqrt (s / 10) * r)
        ∂(volume : Measure ℝ)))
    measurableSet_Ioi
    (by filter_upwards with s; exact ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

private lemma gammaENN10_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : gammaENN10 s = 0 := by
  unfold gammaENN10 gammaPDFReal
  by_cases h : 0 ≤ s
  · have hs_eq : s = 0 := le_antisymm hs h
    subst s
    have hpow : (0:ℝ) ^ ((5:ℝ) - 1) = 0 := by
      rw [show (5:ℝ) - 1 = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    simp [hpow]
  · simp [h]

private lemma main_stepC (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s in Set.Ioi (0:ℝ), gammaENN10 s *
          (ENNReal.ofReal (Real.sqrt (s / 10)) *
            (∫⁻ r : ℝ, g r * phiENN (Real.sqrt (s / 10) * r)
              ∂(volume : Measure ℝ))) ∂(volume : Measure ℝ))
      = ∫⁻ r : ℝ, g r *
          (∫⁻ s in Set.Ioi (0:ℝ), gammaENN10 s *
            (ENNReal.ofReal (Real.sqrt (s / 10)) *
              phiENN (Real.sqrt (s / 10) * r)) ∂(volume : Measure ℝ))
          ∂(volume : Measure ℝ) := by
  let H : ℝ → ℝ → ℝ≥0∞ := fun s r =>
    g r * (gammaENN10 s * (ENNReal.ofReal (Real.sqrt (s / 10)) *
      phiENN (Real.sqrt (s / 10) * r)))
  have hpoint : ∀ s : ℝ,
      gammaENN10 s * (ENNReal.ofReal (Real.sqrt (s / 10)) *
        (∫⁻ r : ℝ, g r * phiENN (Real.sqrt (s / 10) * r) ∂(volume : Measure ℝ)))
      = ∫⁻ r : ℝ, H s r ∂(volume : Measure ℝ) := by
    intro s
    have hA : ENNReal.ofReal (Real.sqrt (s / 10)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hG : gammaENN10 s ≠ ⊤ := by
      unfold gammaENN10; exact ENNReal.ofReal_ne_top
    calc
      gammaENN10 s * (ENNReal.ofReal (Real.sqrt (s / 10)) *
          (∫⁻ r : ℝ, g r * phiENN (Real.sqrt (s / 10) * r) ∂(volume : Measure ℝ)))
          = gammaENN10 s * (∫⁻ r : ℝ,
              ENNReal.ofReal (Real.sqrt (s / 10)) *
                (g r * phiENN (Real.sqrt (s / 10) * r)) ∂(volume : Measure ℝ)) := by
            rw [lintegral_const_mul' _ _ hA]
      _ = ∫⁻ r : ℝ, gammaENN10 s *
            (ENNReal.ofReal (Real.sqrt (s / 10)) *
              (g r * phiENN (Real.sqrt (s / 10) * r))) ∂(volume : Measure ℝ) := by
            rw [lintegral_const_mul' _ _ hG]
      _ = ∫⁻ r : ℝ, H s r ∂(volume : Measure ℝ) := by
            apply lintegral_congr
            intro r
            dsimp [H]
            simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [show (∫⁻ s in Set.Ioi (0:ℝ), gammaENN10 s *
        (ENNReal.ofReal (Real.sqrt (s / 10)) *
          (∫⁻ r : ℝ, g r * phiENN (Real.sqrt (s / 10) * r) ∂(volume : Measure ℝ)))
        ∂(volume : Measure ℝ))
      = ∫⁻ s in Set.Ioi (0:ℝ), (∫⁻ r : ℝ, H s r ∂(volume : Measure ℝ))
        ∂(volume : Measure ℝ) from by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s hs; exact hpoint s]
  have hExtend : (∫⁻ s in Set.Ioi (0:ℝ), (∫⁻ r : ℝ, H s r ∂(volume : Measure ℝ))
        ∂(volume : Measure ℝ))
      = ∫⁻ s : ℝ, (∫⁻ r : ℝ, H s r ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Set.Ioi (0:ℝ)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have hsle : s ≤ 0 := le_of_not_gt (by simpa using hs)
      have hzero := gammaENN10_eq_zero_of_nonpos hsle
      have hHzero : (fun r : ℝ => H s r) = fun _ : ℝ => (0:ℝ≥0∞) := by
        funext r
        dsimp [H]
        simp [hzero]
      rw [hHzero, lintegral_zero]
  rw [hExtend]
  have hHmeas : Measurable (Function.uncurry H) := by
    dsimp [H]
    have hphi_comp : Measurable (fun p : ℝ × ℝ => phiENN (Real.sqrt (p.1 / 10) * p.2)) :=
      measurable_phiENN.comp (by fun_prop)
    have hof_sqrt : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sqrt (p.1 / 10))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hgamma : Measurable (fun p : ℝ × ℝ => gammaENN10 p.1) :=
      measurable_gammaENN10.comp measurable_fst
    have hg2 : Measurable (fun p : ℝ × ℝ => g p.2) := hg.comp measurable_snd
    exact hg2.mul (hgamma.mul (hof_sqrt.mul hphi_comp))
  have hHae : AEMeasurable (Function.uncurry H) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hHmeas.aemeasurable
  have hswap : (∫⁻ s : ℝ, (∫⁻ r : ℝ, H s r ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ))
      = ∫⁻ r : ℝ, (∫⁻ s : ℝ, H s r ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) := by
    calc
      (∫⁻ s : ℝ, (∫⁻ r : ℝ, H s r ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ))
          = ∫⁻ z : ℝ × ℝ, Function.uncurry H z
              ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
              (lintegral_prod (Function.uncurry H) hHae).symm
      _ = ∫⁻ r : ℝ, (∫⁻ s : ℝ, Function.uncurry H (s, r)
              ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) :=
              lintegral_prod_symm (Function.uncurry H) hHae
      _ = ∫⁻ r : ℝ, (∫⁻ s : ℝ, H s r ∂(volume : Measure ℝ))
              ∂(volume : Measure ℝ) := by
            apply lintegral_congr
            intro r
            apply lintegral_congr
            intro s
            rfl
  rw [hswap]
  apply lintegral_congr
  intro r
  have hFmeas : AEMeasurable (fun s : ℝ => gammaENN10 s *
      (ENNReal.ofReal (Real.sqrt (s / 10)) * phiENN (Real.sqrt (s / 10) * r)))
      (volume : Measure ℝ) := by
    apply AEMeasurable.mul measurable_gammaENN10.aemeasurable
    apply AEMeasurable.mul (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    exact (measurable_phiENN.comp (by fun_prop)).aemeasurable
  have hpull : (∫⁻ s : ℝ, H s r ∂(volume : Measure ℝ)) =
      g r * (∫⁻ s : ℝ, gammaENN10 s *
        (ENNReal.ofReal (Real.sqrt (s / 10)) * phiENN (Real.sqrt (s / 10) * r))
        ∂(volume : Measure ℝ)) := by
    have hHfun : (fun s : ℝ => H s r) =
        fun s : ℝ => g r * (gammaENN10 s *
          (ENNReal.ofReal (Real.sqrt (s / 10)) * phiENN (Real.sqrt (s / 10) * r))) := by
      funext s; rfl
    rw [hHfun, lintegral_const_mul'' (g r) hFmeas]
  rw [hpull]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Set.Ioi (0:ℝ)
  · rw [Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs]
    have hsle : s ≤ 0 := le_of_not_gt (by simpa using hs)
    have hzero := gammaENN10_eq_zero_of_nonpos hsle
    simp [hzero]

private lemma continuous_studentTPDF10 : Continuous (studentTPDFReal 10) := by
  unfold studentTPDFReal
  have hbase : Continuous (fun x : ℝ => 1 + x^2 / 10) := by fun_prop
  have hrpow : Continuous (fun x : ℝ => (1 + x^2 / 10) ^ (-((10:ℝ) + 1) / 2)) :=
    hbase.rpow_const (fun x => Or.inl (by positivity))
  exact continuous_const.mul hrpow

private lemma measurable_studentTPDF10 :
    Measurable (fun x : ℝ => ENNReal.ofReal (studentTPDFReal 10 x)) :=
  continuous_studentTPDF10.measurable.ennreal_ofReal

private lemma main_stepD (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ r : ℝ, g r *
        (∫⁻ s in Set.Ioi (0:ℝ), gammaENN10 s *
          (ENNReal.ofReal (Real.sqrt (s / 10)) *
            phiENN (Real.sqrt (s / 10) * r)) ∂(volume : Measure ℝ))
        ∂(volume : Measure ℝ))
      = ∫⁻ r : ℝ, g r ∂(studentTMeasure 10) := by
  have h1 : (∫⁻ r : ℝ, g r *
        (∫⁻ s in Set.Ioi (0:ℝ), gammaENN10 s *
          (ENNReal.ofReal (Real.sqrt (s / 10)) *
            phiENN (Real.sqrt (s / 10) * r)) ∂(volume : Measure ℝ))
        ∂(volume : Measure ℝ))
      = ∫⁻ r : ℝ, g r * ENNReal.ofReal (studentTPDFReal 10 r)
        ∂(volume : Measure ℝ) := by
    apply lintegral_congr
    intro r
    rw [inner_lint_eq r]
  rw [h1]
  unfold studentTMeasure
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ)
    measurable_studentTPDF10 hg]
  apply lintegral_congr
  intro r
  exact mul_comm _ _

private lemma map_ratio_eq_studentT :
    Measure.map ratioFun ((gaussianReal 0 1).prod (gammaMeasure 5 (1/2))) =
      studentTMeasure 10 := by
  refine Measure.ext_of_lintegral (studentTMeasure 10) ?_
  intro g hg
  rw [lintegral_map hg ratioFun_measurable]
  rw [main_stepA g hg]
  rw [main_stepB g hg]
  rw [main_stepC g hg]
  rw [main_stepD g hg]

private lemma div_sqrt_div_sq_eq (x a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    x / Real.sqrt a = (x / c) / Real.sqrt (a / c^2) := by
  by_cases ha0 : a = 0
  · subst a
    simp
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    rw [Real.sqrt_div ha (c^2), Real.sqrt_sq hc.le]
    have ha_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
    field_simp [ha_pos.ne', hc.ne']

private lemma ratio27_eq_R {Ω : Type*} (σ : ℝ) (hσ : 0 < σ)
    (Z : Fin 11 → Ω → ℝ) (W : Fin 11 → Ω → ℝ)
    (hW : ∀ i : Fin 11, ∀ ω, W i ω = Z i ω / σ) (ω : Ω) :
    ratio27 Z ω = W 0 ω /
      Real.sqrt ((∑ i : Fin 10, (W (Fin.succ i) ω)^2) / 10) := by
  have hsumW : (∑ i : Fin 10, (W (Fin.succ i) ω)^2) =
      (∑ i : Fin 10, (Z (Fin.succ i) ω)^2) / σ^2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hW (Fin.succ i) ω, div_pow]
  have hdiv : ((∑ i : Fin 10, (W (Fin.succ i) ω)^2) / 10) =
      (((1/10 : ℝ) * ∑ i : Fin 10, (Z (Fin.succ i) ω)^2) / σ^2) := by
    rw [hsumW]
    field_simp
  have hA : 0 ≤ (1/10 : ℝ) * ∑ i : Fin 10, (Z (Fin.succ i) ω)^2 := by positivity
  have h := div_sqrt_div_sq_eq (Z 0 ω)
    ((1/10 : ℝ) * ∑ i : Fin 10, (Z (Fin.succ i) ω)^2) σ hA hσ
  unfold ratio27
  rw [hW 0 ω, hdiv]
  exact h

set_option linter.flexible false in
theorem p2_7 : p2_7_stmt := by
  intro σ hσ Ω _ P hP Z hIndep hLaw
  let W : Fin 11 → Ω → ℝ := fun i ω => Z i ω / σ
  have hW_law : ∀ i : Fin 11, HasLaw (W i) (gaussianReal 0 1) P := by
    intro i
    have h := gaussianReal_div_const (hLaw i) σ
    have hv : normalVariance σ / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 := by
      have hden : NNReal.mk (σ ^ 2) (sq_nonneg σ) = normalVariance σ := rfl
      rw [hden]
      have hne : normalVariance σ ≠ 0 := by
        intro hz
        have hcoe : (normalVariance σ : ℝ) = 0 := by rw [hz]; rfl
        simp [normalVariance] at hcoe
        exact (ne_of_gt (sq_pos_of_pos hσ)) hcoe
      exact div_self hne
    have h0 : (0:ℝ) / σ = 0 := by simp
    simpa [h0, hv] using h
  have hW_indep : iIndepFun W P := by
    have h := hIndep.comp (fun (_ : Fin 11) (x : ℝ) => x / σ)
      (fun _ => by fun_prop)
    simpa [W, Function.comp_def] using h
  let X10 : Fin 10 → Ω → ℝ := fun i => W (Fin.succ i)
  let T : Ω → ℝ := fun ω => ∑ i : Fin 10, (X10 i ω)^2
  let U : Ω → ℝ := W 0
  have hX10_indep : iIndepFun X10 P :=
    iIndepFun.precomp (g := Fin.succ) (Fin.succ_injective 10) hW_indep
  have hX10_law : ∀ i : Fin 10, HasLaw (X10 i) (gaussianReal 0 1) P :=
    fun i => hW_law (Fin.succ i)
  have hT_law : HasLaw T (gammaMeasure 5 (1/2)) P := by
    have h := awesome_exams.ma212.final.y2021_fall.p1_5.chiSquare_of_stdNormal 10 (by norm_num)
      P X10 hX10_indep hX10_law
    have hchi : awesome_exams.ma212.final.y2021_fall.p1_5.chiSquareMeasure 10 =
        gammaMeasure 5 (1/2) := by
      unfold awesome_exams.ma212.final.y2021_fall.p1_5.chiSquareMeasure
      norm_num
    have h' : HasLaw (fun ω : Ω => ∑ i : Fin 10, (X10 i ω)^2)
        (awesome_exams.ma212.final.y2021_fall.p1_5.chiSquareMeasure 10) P := h
    rw [hchi] at h'
    simpa [T] using h' 
  have hU_law : HasLaw U (gaussianReal 0 1) P := hW_law 0
  let gfun : Fin 11 → ℝ → ℝ := fun i x => if i = 0 then x else x^2
  have hg_meas : ∀ i : Fin 11, Measurable (gfun i) := by
    intro i
    dsimp [gfun]
    split_ifs <;> fun_prop
  have hG_indep : iIndepFun (fun i ω => gfun i (W i ω)) P :=
    hW_indep.comp gfun hg_meas
  have hG_meas : ∀ i : Fin 11, AEMeasurable (fun ω => gfun i (W i ω)) P :=
    fun i => (hg_meas i).comp_aemeasurable (hW_law i).aemeasurable
  have hs_not : (0 : Fin 11) ∉ Finset.univ.image (Fin.succ : Fin 10 → Fin 11) := by
    simp [Fin.succ_ne_zero]
  have hsum_g : (∑ j ∈ Finset.univ.image (Fin.succ : Fin 10 → Fin 11),
        fun ω : Ω => gfun j (W j ω)) = T := by
    funext ω
    rw [Finset.sum_apply]
    rw [Finset.sum_image (f := fun j : Fin 11 => gfun j (W j ω))
      ((Fin.succ_injective 10).injOn)]
    simp [T, X10, gfun]
  have hG0 : (fun ω : Ω => gfun 0 (W 0 ω)) = U := by
    funext ω
    simp [gfun, U]
  have hUT_indep : U ⟂ᵢ[P] T := by
    have h := hG_indep.indepFun_finsetSum_of_notMem₀ hG_meas hs_not
    rw [hsum_g, hG0] at h
    exact h.symm
  have hPair : HasLaw (fun ω : Ω => (U ω, T ω))
      ((gaussianReal 0 1).prod (gammaMeasure 5 (1/2))) P :=
    IndepFun.hasLaw_prod hU_law hT_law hUT_indep
  have hratio_law : HasLaw ratioFun (studentTMeasure 10)
      ((gaussianReal 0 1).prod (gammaMeasure 5 (1/2))) :=
    ⟨ratioFun_measurable.aemeasurable, map_ratio_eq_studentT⟩
  have hR_law : HasLaw
      (ratioFun ∘ fun ω : Ω => (U ω, T ω)) (studentTMeasure 10) P :=
    HasLaw.comp hratio_law hPair
  have hR_eq : (ratioFun ∘ fun ω : Ω => (U ω, T ω)) =
      fun ω : Ω => U ω / Real.sqrt (T ω / 10) := by
    funext ω
    rfl
  rw [hR_eq] at hR_law
  refine hR_law.congr (Eventually.of_forall fun ω => ?_)
  simpa [U, T, X10] using ratio27_eq_R σ hσ Z W (fun i ω => rfl) ω


end

end awesome_exams.ma212.final.y2021_fall.p2_7
