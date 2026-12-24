module

public import awesome_exams.ma212.final.y2022_fall.p3_4.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.deprecated false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p3_4

open MeasureTheory
open scoped ProbabilityTheory Real

public section

private lemma popPDF34_nonneg (θ : ℝ) (x : ℝ) : 0 ≤ popPDF34 θ x := by
  unfold popPDF34
  split_ifs with h
  · exact mul_nonneg (Real.sqrt_nonneg θ) (Real.rpow_nonneg h.1 _)
  · rfl

private lemma popPDF34_pos {θ x : ℝ} (hθ : 0 < θ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < popPDF34 θ x := by
  unfold popPDF34
  rw [if_pos ⟨hx0.le, hx1.le⟩]
  exact mul_pos (Real.sqrt_pos_of_pos hθ) (Real.rpow_pos_of_pos hx0 _)

private lemma measurable_popPDF34 (θ : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (popPDF34 θ x)) := by
  apply Measurable.ennreal_ofReal
  unfold popPDF34
  simp only [Real.rpow_eq_pow]
  exact Measurable.ite measurableSet_Icc
    (measurable_const.mul (measurable_id.pow_const (Real.sqrt θ - 1)))
    measurable_const

private lemma moment_popPDF34 {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, x ∂popMeasure34 θ = Real.sqrt θ / (Real.sqrt θ + 1) := by
  have hsqrtpos : 0 < Real.sqrt θ := Real.sqrt_pos_of_pos hθ
  rw [popMeasure34,
    integral_withDensity_eq_integral_toReal_smul (measurable_popPDF34 θ)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (popPDF34_nonneg θ _), smul_eq_mul]
  have hid : (fun x : ℝ => popPDF34 θ x * x) =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun x : ℝ => Real.sqrt θ * x ^ (Real.sqrt θ - 1) * x) := by
    funext x
    unfold popPDF34
    by_cases h : 0 ≤ x ∧ x ≤ 1 <;> simp [h]
  rw [hid, MeasureTheory.integral_indicator measurableSet_Icc]
  have h1 : ∫ x in Set.Icc (0 : ℝ) 1,
        Real.sqrt θ * x ^ (Real.sqrt θ - 1) * x =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        Real.sqrt θ * x ^ (Real.sqrt θ - 1) * x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
  have h2 : ∫ x in Set.Ioo (0 : ℝ) 1,
        Real.sqrt θ * x ^ (Real.sqrt θ - 1) * x =
      ∫ x in Set.Ioo (0 : ℝ) 1, Real.sqrt θ * x ^ Real.sqrt θ := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hxpos : 0 < x := hx.1
    have hpow : x ^ (Real.sqrt θ - 1) * x = x ^ Real.sqrt θ := by
      calc x ^ (Real.sqrt θ - 1) * x
          = x ^ (Real.sqrt θ - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((Real.sqrt θ - 1) + 1) := by rw [Real.rpow_add hxpos]
        _ = x ^ Real.sqrt θ := by
          congr 1
          ring
    change Real.sqrt θ * x ^ (Real.sqrt θ - 1) * x =
      Real.sqrt θ * x ^ Real.sqrt θ
    rw [mul_assoc, hpow]
  have h3 : ∫ x in Set.Ioo (0 : ℝ) 1, Real.sqrt θ * x ^ Real.sqrt θ =
      ∫ x in (0 : ℝ)..1, Real.sqrt θ * x ^ Real.sqrt θ := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h1, h2, h3, intervalIntegral.integral_const_mul]
  have hpow := integral_rpow (a := (0 : ℝ)) (b := 1) (r := Real.sqrt θ)
    (Or.inl (by linarith : (-1 : ℝ) < Real.sqrt θ))
  rw [hpow]
  have hpos : 0 < Real.sqrt θ + 1 := by linarith
  have h0pow : (0 : ℝ) ^ (Real.sqrt θ + 1) = 0 := Real.zero_rpow (by positivity)
  rw [Real.one_rpow, h0pow]
  field_simp [hpos.ne']
  ring

private lemma sampleMean_bounds {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → ℝ}
    (hxs : ∀ i, 0 < xs i ∧ xs i < 1) :
    0 < sampleMean n xs ∧ sampleMean n xs < 1 := by
  have hposn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hposn
  let i0 : Fin n := ⟨0, hposn⟩
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨i0, Finset.mem_univ i0⟩
  have hsum_pos : 0 < ∑ i : Fin n, xs i :=
    Finset.sum_pos (fun i _ => (hxs i).1) hnonempty
  have hsum_lt : ∑ i : Fin n, xs i < (n : ℝ) := by
    have hlt : ∑ i : Fin n, xs i < ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hxs i).2)
        ⟨i0, Finset.mem_univ i0, (hxs i0).2⟩
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt
  unfold sampleMean
  constructor
  · exact mul_pos (inv_pos.mpr hnR) hsum_pos
  · have h2 := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hnR)
    have hinv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hnR.ne'
    simpa [hinv] using h2

private lemma sampleMean_solvable {n : ℕ} (hn : 1 ≤ n) {xs : Fin n → ℝ}
    (hxs : ∀ i, 0 < xs i ∧ xs i < 1) {θ : ℝ} (hθ : 0 < θ) :
    (sampleMean n xs = Real.sqrt θ / (Real.sqrt θ + 1) ↔
      θ = (sampleMean n xs / (1 - sampleMean n xs)) ^ 2) := by
  have hbounds := sampleMean_bounds hn hxs
  have hm0 : 0 < sampleMean n xs := hbounds.1
  have hm1 : sampleMean n xs < 1 := hbounds.2
  have h1m : 1 - sampleMean n xs ≠ 0 := by linarith
  have hden : Real.sqrt θ + 1 ≠ 0 := by
    have := Real.sqrt_pos_of_pos hθ
    linarith
  constructor
  · intro hm
    have hmul : sampleMean n xs * (Real.sqrt θ + 1) = Real.sqrt θ := by
      have h := congrArg (fun t => t * (Real.sqrt θ + 1)) hm
      field_simp [hden] at h
      exact h
    have hs : Real.sqrt θ = sampleMean n xs / (1 - sampleMean n xs) := by
      have hx : Real.sqrt θ * (1 - sampleMean n xs) = sampleMean n xs := by linarith
      calc Real.sqrt θ = Real.sqrt θ * (1 - sampleMean n xs) / (1 - sampleMean n xs) := by
            field_simp [h1m]
        _ = sampleMean n xs / (1 - sampleMean n xs) := by rw [hx]
    rw [← Real.sq_sqrt hθ.le, hs]
  · intro hθ_eq
    have hratio_pos : 0 < sampleMean n xs / (1 - sampleMean n xs) :=
      div_pos hm0 (by linarith)
    have hs : Real.sqrt θ = sampleMean n xs / (1 - sampleMean n xs) := by
      rw [hθ_eq, Real.sqrt_sq (div_nonneg hm0.le (by linarith))]
    rw [hs]
    have hmne : sampleMean n xs ≠ 0 := ne_of_gt hm0
    field_simp [h1m, hmne]
    ring

private lemma log_likelihood34 {n : ℕ} {xs : Fin n → ℝ}
    (hxs : ∀ i, 0 < xs i ∧ xs i < 1) {θ : ℝ} (hθ : 0 < θ) :
    Real.log (likelihood34 n xs θ) =
      (n : ℝ) * (Real.log θ / 2) +
        (Real.sqrt θ - 1) * ∑ i : Fin n, Real.log (xs i) := by
  unfold likelihood34
  have hterm : ∀ i : Fin n,
      Real.log (popPDF34 θ (xs i)) =
        Real.log θ / 2 + (Real.sqrt θ - 1) * Real.log (xs i) := by
    intro i
    have hxi := hxs i
    have hpdf : popPDF34 θ (xs i) =
        Real.sqrt θ * (xs i) ^ (Real.sqrt θ - 1) := by
      unfold popPDF34
      rw [ite_eq_left ⟨hxi.1.le, hxi.2.le⟩]
      simp only [Real.rpow_eq_pow]
    rw [hpdf]
    have hsqrtnz : Real.sqrt θ ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hθ)
    have hrpowpos : 0 < (xs i) ^ (Real.sqrt θ - 1) :=
      Real.rpow_pos_of_pos hxi.1 _
    rw [Real.log_mul hsqrtnz hrpowpos.ne', Real.log_sqrt hθ.le,
      Real.log_rpow hxi.1]
  calc Real.log (∏ i : Fin n, popPDF34 θ (xs i))
      = ∑ i : Fin n, Real.log (popPDF34 θ (xs i)) := by
        rw [Real.log_prod]
        intro i _
        exact (popPDF34_pos hθ (hxs i).1 (hxs i).2).ne'
    _ = ∑ i : Fin n,
          (Real.log θ / 2 + (Real.sqrt θ - 1) * Real.log (xs i)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
    _ = (n : ℝ) * (Real.log θ / 2) +
          (Real.sqrt θ - 1) * ∑ i : Fin n, Real.log (xs i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

theorem p3_4_1 : p3_4_1_stmt := by
  constructor
  · intro θ hθ
    exact moment_popPDF34 hθ
  · intro n hn xs hxs θ hθ
    rw [moment_popPDF34 hθ]
    exact sampleMean_solvable hn hxs hθ

theorem p3_4_2 : p3_4_2_stmt := by
  intro n hn xs hxs
  let T : ℝ := ∑ i : Fin n, Real.log (xs i)
  have hposn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hposn
  let i0 : Fin n := ⟨0, hposn⟩
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨i0, Finset.mem_univ i0⟩
  have hlog_neg : ∀ i : Fin n, Real.log (xs i) < 0 := by
    intro i
    exact Real.log_neg (hxs i).1 (hxs i).2
  have hTneg : T < 0 := by
    have hsum : 0 < ∑ i : Fin n, -Real.log (xs i) :=
      Finset.sum_pos (fun i _ => neg_pos.mpr (hlog_neg i)) hnonempty
    simp only [Finset.sum_neg_distrib] at hsum
    change T < 0
    linarith
  have hTne : T ≠ 0 := ne_of_lt hTneg
  let s : ℝ := (n : ℝ) / (-T)
  have hs_pos : 0 < s := div_pos hnR (by linarith)
  have htheta_pos : 0 < (n : ℝ) ^ 2 / T ^ 2 := by
    have hT2 : 0 < T ^ 2 := by nlinarith [sq_nonneg T]
    positivity
  have htheta_eq : (n : ℝ) ^ 2 / T ^ 2 = s ^ 2 := by
    dsimp [s]
    have hnegT : -T ≠ 0 := by linarith
    field_simp [hTne, hnegT]
  have hsqrt_hat : Real.sqrt ((n : ℝ) ^ 2 / T ^ 2) = s := by
    rw [htheta_eq, Real.sqrt_sq hs_pos.le]
  have hL_pos : ∀ {θ : ℝ}, 0 < θ → 0 < likelihood34 n xs θ := by
    intro θ hθ
    unfold likelihood34
    apply Finset.prod_pos
    intro i _
    exact popPDF34_pos hθ (hxs i).1 (hxs i).2
  refine ⟨?_, ?_⟩
  · change 0 < (n : ℝ) ^ 2 / T ^ 2
    exact htheta_pos
  · intro θ hθ
    let t : ℝ := Real.sqrt θ
    have ht_pos : 0 < t := Real.sqrt_pos_of_pos hθ
    have hlog_theta : Real.log θ = 2 * Real.log t := by
      have hsq : θ = t ^ 2 := by
        dsimp [t]
        exact (Real.sq_sqrt hθ.le).symm
      rw [hsq, Real.log_pow]
      norm_num
    have hlog_hat : Real.log ((n : ℝ) ^ 2 / T ^ 2) = 2 * Real.log s := by
      rw [htheta_eq, Real.log_pow]
      norm_num
    have hlog_le :
        Real.log (likelihood34 n xs θ) ≤
          Real.log (likelihood34 n xs ((n : ℝ) ^ 2 / T ^ 2)) := by
      rw [log_likelihood34 hxs hθ, log_likelihood34 hxs htheta_pos]
      rw [hlog_theta, hlog_hat, hsqrt_hat]
      let c : ℝ := -T
      have hcpos : 0 < c := by linarith
      have hsc : s * c = (n : ℝ) := by
        dsimp [s, c]
        field_simp [hTne]
      have hlogy := Real.log_le_sub_one_of_pos (div_pos ht_pos hs_pos)
      rw [Real.log_div ht_pos.ne' hs_pos.ne'] at hlogy
      have hmul : (n : ℝ) * (Real.log t - Real.log s) ≤
          (n : ℝ) * (t / s - 1) :=
        mul_le_mul_of_nonneg_left hlogy hnR.le
      have hrw : (n : ℝ) * (t / s - 1) = c * t - c * s := by
        have hn_eq : (n : ℝ) = s * c := hsc.symm
        rw [hn_eq]
        field_simp [hs_pos.ne']
      have hmain : (n : ℝ) * Real.log t - (n : ℝ) * Real.log s ≤ c * t - c * s := by
        linarith
      have hT_eq : T = -c := by ring
      change (n : ℝ) * (2 * Real.log t / 2) + (t - 1) * T ≤
        (n : ℝ) * (2 * Real.log s / 2) + (s - 1) * T
      rw [show (n : ℝ) * (2 * Real.log t / 2) = (n : ℝ) * Real.log t by ring,
        show (n : ℝ) * (2 * Real.log s / 2) = (n : ℝ) * Real.log s by ring,
        hT_eq]
      linarith
    exact (Real.log_le_log_iff (hL_pos hθ) (hL_pos htheta_pos)).mp hlog_le

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2⟩

end

end awesome_exams.ma212.final.y2022_fall.p3_4
