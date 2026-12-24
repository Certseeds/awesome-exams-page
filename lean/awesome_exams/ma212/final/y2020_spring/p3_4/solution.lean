module

public import awesome_exams.ma212.final.y2020_spring.p3_4.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p3_4

public section

open MeasureTheory
open scoped ENNReal

private lemma density34_eq_of_mem {θ x : ℝ} (hx : 0 < x ∧ x < 1) :
    density34 θ x = θ * Real.rpow x (θ - 1) := by
  unfold density34
  rw [if_pos hx]

private lemma likelihood34_eq {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) (θ : ℝ) :
    likelihood34 n x θ =
      θ ^ n * Real.exp ((θ - 1) * ∑ i : Fin n, Real.log (x i)) := by
  unfold likelihood34
  have hterm : ∀ i : Fin n,
      density34 θ (x i) = θ * Real.exp (Real.log (x i) * (θ - 1)) := by
    intro i
    rw [density34_eq_of_mem (hx i)]
    exact congrArg (fun z => θ * z) (Real.rpow_def_of_pos (hx i).1 (θ - 1))
  calc
    (∏ i : Fin n, density34 θ (x i))
        = ∏ i : Fin n, (θ * Real.exp (Real.log (x i) * (θ - 1))) :=
      Finset.prod_congr rfl (fun i _ => hterm i)
    _ = (∏ _ : Fin n, θ) * ∏ i : Fin n, Real.exp (Real.log (x i) * (θ - 1)) :=
      Finset.prod_mul_distrib
    _ = θ ^ n * ∏ i : Fin n, Real.exp (Real.log (x i) * (θ - 1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = θ ^ n * Real.exp (∑ i : Fin n, Real.log (x i) * (θ - 1)) := by
      rw [Real.exp_sum]
    _ = θ ^ n * Real.exp ((θ - 1) * ∑ i : Fin n, Real.log (x i)) := by
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

private lemma likelihood34_pos {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) {θ : ℝ} (hθ : 0 < θ) :
    0 < likelihood34 n x θ := by
  rw [likelihood34_eq hx θ]
  have hpow : 0 < θ ^ n := pow_pos hθ n
  positivity

private lemma logsum_neg {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) :
    (∑ i : Fin n, Real.log (x i)) < 0 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_neg (s := Finset.univ)
    (fun i _ => Real.log_neg (hx i).1 (hx i).2) Finset.univ_nonempty

private lemma likelihood34_exp {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) {θ : ℝ} (hθ : 0 < θ) :
    likelihood34 n x θ =
      Real.exp ((n : ℝ) * Real.log θ + (θ - 1) * ∑ i : Fin n, Real.log (x i)) := by
  rw [likelihood34_eq hx θ]
  have hpow : θ ^ n = Real.exp ((n : ℝ) * Real.log θ) := by
    rw [Real.exp_nat_mul, Real.exp_log hθ]
  rw [hpow, ← Real.exp_add]

private lemma exponent_diff_eq (n : ℕ) {θ θstar S : ℝ} (hθ : 0 < θ) (hθstar : 0 < θstar)
    (hprod : θstar * S = -(n : ℝ)) :
    ((n : ℝ) * Real.log θ + (θ - 1) * S) -
        ((n : ℝ) * Real.log θstar + (θstar - 1) * S) =
      (n : ℝ) * (Real.log (θ / θstar) - (θ / θstar - 1)) := by
  let r : ℝ := θ / θstar
  have hrpos : 0 < r := div_pos hθ hθstar
  have hθeq : θ = r * θstar := by
    dsimp [r]; field_simp [hθstar.ne']
  have hlog : Real.log θ = Real.log r + Real.log θstar := by
    rw [hθeq, Real.log_mul hrpos.ne' hθstar.ne']
  have hcalc :
      ((n : ℝ) * Real.log θ + (θ - 1) * S) -
          ((n : ℝ) * Real.log θstar + (θstar - 1) * S) =
        (n : ℝ) * Real.log r + (r - 1) * (θstar * S) := by
    rw [hlog, hθeq]
    ring
  rw [hcalc, hprod]
  dsimp [r]
  ring

private lemma mle34_isMax {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) :
    (0 < mle34 n x) ∧
      (∀ θ : ℝ, 0 < θ → likelihood34 n x θ ≤ likelihood34 n x (mle34 n x)) ∧
      (∀ θ : ℝ, 0 < θ → likelihood34 n x θ = likelihood34 n x (mle34 n x) →
        θ = mle34 n x) := by
  let S : ℝ := ∑ i : Fin n, Real.log (x i)
  have hSneg : S < 0 := logsum_neg hn hx
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let θstar : ℝ := mle34 n x
  have hθstar_eq : θstar = -(n : ℝ) / S := rfl
  have hθstar_pos : 0 < θstar := by
    rw [hθstar_eq]
    exact div_pos_of_neg_of_neg (by linarith) hSneg
  have hθstar_mul : θstar * S = -(n : ℝ) := by
    rw [hθstar_eq]
    field_simp [hSneg.ne']
    rw [div_self (ne_of_lt hSneg)]
  refine ⟨hθstar_pos, ?_, ?_⟩
  · intro θ hθ
    have hExpθ := likelihood34_exp hx hθ
    have hExpstar := likelihood34_exp hx hθstar_pos
    let r : ℝ := θ / θstar
    have hrpos : 0 < r := div_pos hθ hθstar_pos
    have hlog_le : Real.log r - (r - 1) ≤ 0 := by
      linarith [Real.log_le_sub_one_of_pos hrpos]
    have hmult : (n : ℝ) * (Real.log r - (r - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnpos.le hlog_le
    have hdiff := exponent_diff_eq n hθ hθstar_pos hθstar_mul
    have hexp_le : (n : ℝ) * Real.log θ + (θ - 1) * S ≤
        (n : ℝ) * Real.log θstar + (θstar - 1) * S := by
      dsimp [r] at hlog_le hmult
      linarith
    calc
      likelihood34 n x θ =
          Real.exp ((n : ℝ) * Real.log θ + (θ - 1) * S) := hExpθ
      _ ≤ Real.exp ((n : ℝ) * Real.log θstar + (θstar - 1) * S) :=
        Real.exp_le_exp.mpr hexp_le
      _ = likelihood34 n x θstar := hExpstar.symm
  · intro θ hθ heq
    have hExpθ := likelihood34_exp hx hθ
    have hExpstar := likelihood34_exp hx hθstar_pos
    have hexpeq : (n : ℝ) * Real.log θ + (θ - 1) * S =
        (n : ℝ) * Real.log θstar + (θstar - 1) * S := by
      rw [hExpθ, hExpstar] at heq
      exact Real.exp_eq_exp.mp heq
    let r : ℝ := θ / θstar
    have hrpos : 0 < r := div_pos hθ hθstar_pos
    have hdiff := exponent_diff_eq n hθ hθstar_pos hθstar_mul
    have hzero : (n : ℝ) * (Real.log r - (r - 1)) = 0 := by
      have : ((n : ℝ) * Real.log θ + (θ - 1) * S) -
          ((n : ℝ) * Real.log θstar + (θstar - 1) * S) = 0 := by linarith
      rw [hdiff] at this
      simpa [r] using this
    have hlogeq : Real.log r - (r - 1) = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hnpos.ne'
      · exact h
    have hrm1 : r = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hrpos hne
      linarith
    have hθeq : θ = r * θstar := by
      dsimp [r]; field_simp [hθstar_pos.ne']
    rw [hrm1, one_mul] at hθeq
    exact hθeq

theorem p3_4_1 : p3_4_1_stmt := by
  intro n hn x hx
  exact mle34_isMax hn hx


private lemma density34_nonneg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ density34 θ x := by
  unfold density34
  split_ifs with hx
  · have hpos : 0 < Real.rpow x (θ - 1) := Real.rpow_pos_of_pos hx.1 _
    positivity
  · exact le_rfl

private lemma density34_eq_indicator (θ : ℝ) :
    density34 θ = (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ => θ * Real.rpow x (θ - 1)) := by
  funext x
  unfold density34
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · have hx' : 0 < x ∧ x < 1 := hx
    rw [if_pos hx', Set.indicator_of_mem hx]
  · have hx' : ¬ (0 < x ∧ x < 1) := by simpa [Set.mem_Ioo] using hx
    rw [if_neg hx', Set.indicator_of_notMem hx]

private lemma integrable_density34 {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun x : ℝ => density34 θ x) volume := by
  have hInt : IntervalIntegrable (fun x : ℝ => x ^ (θ - 1)) volume (0 : ℝ) 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < θ - 1)
  have hOn : IntegrableOn (fun x : ℝ => x ^ (θ - 1)) (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hInt
  have hOn2 : IntegrableOn (fun x : ℝ => Real.rpow x (θ - 1)) (Set.Ioo (0 : ℝ) 1) volume :=
    MeasureTheory.IntegrableOn.congr_fun hOn
      (by intro x hx; change Real.rpow x (θ - 1) = Real.rpow x (θ - 1); rfl) measurableSet_Ioo
  have hOn3 : IntegrableOn (fun x : ℝ => θ * Real.rpow x (θ - 1)) (Set.Ioo (0 : ℝ) 1) volume :=
    hOn2.integrable.const_mul θ
  have hOn4 : IntegrableOn (fun x : ℝ => density34 θ x) (Set.Ioo (0 : ℝ) 1) volume := by
    refine MeasureTheory.IntegrableOn.congr_fun hOn3 ?_ measurableSet_Ioo
    intro x hx
    dsimp only
    unfold density34
    rw [if_pos (show 0 < x ∧ x < 1 from hx)]
  have hEqInd : (fun x : ℝ => density34 θ x) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ => density34 θ x) := by
    funext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      unfold density34
      rw [if_neg]
      intro h
      exact hx h
  rw [hEqInd]
  exact (integrable_indicator_iff measurableSet_Ioo).2 hOn4

private lemma integral_density34 {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, density34 θ x ∂volume = 1 := by
  rw [density34_eq_indicator θ, integral_indicator measurableSet_Ioo]
  have hconv : (∫ x in Set.Ioo (0 : ℝ) 1, θ * Real.rpow x (θ - 1) ∂volume) =
      ∫ x in (0 : ℝ)..1, θ * Real.rpow x (θ - 1) := by
    calc
      (∫ x in Set.Ioo (0 : ℝ) 1, θ * Real.rpow x (θ - 1) ∂volume)
          = ∫ x in Set.Ioc (0 : ℝ) 1, θ * Real.rpow x (θ - 1) ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ x in (0 : ℝ)..1, θ * Real.rpow x (θ - 1) :=
        (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hconv, intervalIntegral.integral_const_mul]
  have hcongr : (∫ x in (0 : ℝ)..1, Real.rpow x (θ - 1)) =
      ∫ x in (0 : ℝ)..1, x ^ (θ - 1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change Real.rpow x (θ - 1) = Real.rpow x (θ - 1)
    rfl
  rw [hcongr, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < θ - 1))]
  rw [show θ - 1 + 1 = θ by ring]
  rw [Real.one_rpow, Real.zero_rpow hθ.ne']
  field_simp [hθ.ne']
  norm_num

private lemma integral_x_density34 {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, x * density34 θ x ∂volume = θ / (θ + 1) := by
  rw [density34_eq_indicator θ]
  have hEq : (fun x : ℝ => x * (Set.Ioo (0 : ℝ) 1).indicator
      (fun y : ℝ => θ * Real.rpow y (θ - 1)) x) =
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun x : ℝ => x * (θ * Real.rpow x (θ - 1))) := by
    funext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hEq, integral_indicator measurableSet_Ioo]
  have hEqOn : Set.EqOn (fun x : ℝ => x * (θ * Real.rpow x (θ - 1)))
      (fun x : ℝ => θ * Real.rpow x θ) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    have hxpos : 0 < x := hx.1
    dsimp only
    calc
      x * (θ * Real.rpow x (θ - 1)) = θ * (Real.rpow x (θ - 1) * x) := by ring
      _ = θ * (Real.rpow x (θ - 1) * Real.rpow x 1) := by
        congr 2
        symm
        change x ^ (1 : ℝ) = x
        rw [Real.rpow_one]
      _ = θ * Real.rpow x (θ - 1 + 1) := by
        congr 2
        exact (Real.rpow_add hxpos (θ - 1) 1).symm
      _ = θ * Real.rpow x θ := by
        congr 2
        ring
  rw [setIntegral_congr_fun measurableSet_Ioo hEqOn]
  have hconv : (∫ x in Set.Ioo (0 : ℝ) 1, θ * Real.rpow x θ ∂volume) =
      ∫ x in (0 : ℝ)..1, θ * Real.rpow x θ := by
    calc
      (∫ x in Set.Ioo (0 : ℝ) 1, θ * Real.rpow x θ ∂volume)
          = ∫ x in Set.Ioc (0 : ℝ) 1, θ * Real.rpow x θ ∂volume :=
        (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ x in (0 : ℝ)..1, θ * Real.rpow x θ :=
        (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hconv, intervalIntegral.integral_const_mul]
  have hcongr : (∫ x in (0 : ℝ)..1, Real.rpow x θ) = ∫ x in (0 : ℝ)..1, x ^ θ := by
    apply intervalIntegral.integral_congr
    intro x hx
    change Real.rpow x θ = Real.rpow x θ
    rfl
  rw [hcongr, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < θ))]
  have hθ1 : θ + 1 ≠ 0 := by positivity
  rw [Real.one_rpow, Real.zero_rpow hθ1]
  field_simp [hθ1]
  norm_num

private lemma measurable_rpow_const_real (q : ℝ) : Measurable (fun x : ℝ => Real.rpow x q) := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
  change ContinuousOn (fun x : ℝ => x ^ q) ({0} : Set ℝ)ᶜ
  exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl hx)

private lemma measurable_density34 (θ : ℝ) : Measurable (fun x : ℝ => density34 θ x) := by
  unfold density34
  exact Measurable.ite (show MeasurableSet {x : ℝ | 0 < x ∧ x < 1} from measurableSet_Ioo)
    (measurable_const.mul (measurable_rpow_const_real (θ - 1))) measurable_const

private lemma withDensity_apply_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_nn : ∀ a, 0 ≤ g a) {s : Set α}
    (hs : MeasurableSet s) (hint : IntegrableOn g s μ) :
    (μ.withDensity (fun a => ENNReal.ofReal (g a))) s =
      ENNReal.ofReal (∫ a in s, g a ∂μ) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s) hint
    (ae_of_all _ hg_nn)).symm

private lemma measure34_prob {θ : ℝ} (hθ : 0 < θ) : IsProbabilityMeasure (measure34 θ) := by
  constructor
  unfold measure34
  rw [withDensity_apply_eq_ofReal (density34_nonneg hθ) MeasurableSet.univ
    (integrable_density34 hθ).integrableOn]
  rw [show (∫ x in Set.univ, density34 θ x ∂volume) =
      ∫ x : ℝ, density34 θ x ∂volume by simp]
  rw [integral_density34 hθ]
  norm_num

private lemma expectation_measure34 {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, x ∂measure34 θ = θ / (θ + 1) := by
  unfold measure34
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x : ℝ => ENNReal.ofReal (density34 θ x))
    (ENNReal.measurable_ofReal.comp (measurable_density34 θ))
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  calc
    (∫ x : ℝ, (ENNReal.ofReal (density34 θ x)).toReal • x ∂volume)
        = ∫ x : ℝ, density34 θ x * x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (density34_nonneg hθ x), smul_eq_mul]
    _ = ∫ x : ℝ, x * density34 θ x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = θ / (θ + 1) := integral_x_density34 hθ

private lemma sampleMean34_bounds {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) :
    0 < sampleMean34 n x ∧ sampleMean34 n x < 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_pos : 0 < ∑ i : Fin n, x i := by
    apply Finset.sum_pos
    · intro i _
      exact (hx i).1
    · exact Finset.univ_nonempty
  have hsum_lt : (∑ i : Fin n, x i) < (n : ℝ) := by
    have hlt : (∑ i : Fin n, x i) < ∑ _ : Fin n, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact le_of_lt (hx i).2
      · exact ⟨⟨0, hn⟩, by simp, (hx ⟨0, hn⟩).2⟩
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hlt
  unfold sampleMean34
  constructor
  · have hpos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnpos
    exact mul_pos hpos hsum_pos
  · rw [mul_comm, ← div_eq_mul_one_div]
    exact (div_lt_one hnpos).mpr hsum_lt

private lemma moment_equation_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i ∧ x i < 1) {θ : ℝ} (hθ : 0 < θ) :
    (θ / (θ + 1) = sampleMean34 n x) ↔ θ = mom34 n x := by
  let m : ℝ := sampleMean34 n x
  have hm := sampleMean34_bounds hn hx
  have hm0 : 0 < m := hm.1
  have hm1 : m < 1 := hm.2
  have h1m : 1 - m ≠ 0 := by linarith
  have hθ1 : θ + 1 ≠ 0 := by positivity
  constructor
  · intro heq
    have hmul : θ = m * (θ + 1) := by
      have := congrArg (fun z => z * (θ + 1)) heq
      have hcancel : θ / (θ + 1) * (θ + 1) = θ := by
        field_simp [hθ1]
      rw [hcancel] at this
      exact this
    have hprod : θ * (1 - m) = m := by linarith
    have hθ' : θ = m / (1 - m) := by
      rw [eq_div_iff h1m]
      exact hprod
    dsimp [mom34, m]
    exact hθ'
  · intro hθmom
    have hmom : mom34 n x = m / (1 - m) := rfl
    rw [hmom] at hθmom
    rw [hθmom]
    field_simp [hm0.ne', h1m]
    ring

theorem p3_4_2 : p3_4_2_stmt := by
  intro n hn x hx θ hθ
  refine ⟨measure34_prob hθ, ?_⟩
  rw [expectation_measure34 hθ]
  exact moment_equation_iff hn hx hθ

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2⟩

end

end awesome_exams.ma212.final.y2020_spring.p3_4
