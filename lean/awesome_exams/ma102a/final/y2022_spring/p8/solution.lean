module

public import awesome_exams.ma102a.final.y2022_spring.p8.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p8

open Set

public section

/-! # 第 8 题解答 -/

private lemma eig_val_eq {a b c l : ℝ}
    (hl : l ^ 2 - (a + c) * l + (a * c - b ^ 2) = 0) :
    a * b ^ 2 + 2 * b * b * (l - a) + c * (l - a) ^ 2 =
      l * (b ^ 2 + (l - a) ^ 2) := by
  have hdiff : a * b ^ 2 + 2 * b * b * (l - a) + c * (l - a) ^ 2 -
      l * (b ^ 2 + (l - a) ^ 2) =
      -(l - a) * (l ^ 2 - (a + c) * l + (a * c - b ^ 2)) := by ring
  rw [hl] at hdiff
  linarith

private lemma prod_eq_of_root {a b c l : ℝ}
    (hl : l ^ 2 - (a + c) * l + (a * c - b ^ 2) = 0) :
    (a - l) * (c - l) = b ^ 2 := by
  nlinarith [hl]

private lemma prod_eq_of_root' {a b c l : ℝ}
    (hl : l ^ 2 - (a + c) * l + (a * c - b ^ 2) = 0) :
    (l - a) * (l - c) = b ^ 2 := by
  nlinarith [hl]

private lemma quad_low_factor {a b c l x y : ℝ}
    (hl : l ^ 2 - (a + c) * l + (a * c - b ^ 2) = 0) :
    (a - l) * ((a * x ^ 2 + 2 * b * x * y + c * y ^ 2) - l * (x ^ 2 + y ^ 2)) =
      ((a - l) * x + b * y) ^ 2 := by
  have hp := prod_eq_of_root hl
  have hdiff : (a - l) * ((a * x ^ 2 + 2 * b * x * y + c * y ^ 2) -
      l * (x ^ 2 + y ^ 2)) - ((a - l) * x + b * y) ^ 2 =
      ((a - l) * (c - l) - b ^ 2) * y ^ 2 := by ring
  rw [hp] at hdiff
  linarith

private lemma quad_high_factor {a b c l x y : ℝ}
    (hl : l ^ 2 - (a + c) * l + (a * c - b ^ 2) = 0) :
    (l - a) * (l * (x ^ 2 + y ^ 2) - (a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) =
      ((l - a) * x - b * y) ^ 2 := by
  have hp := prod_eq_of_root' hl
  have hdiff : (l - a) * (l * (x ^ 2 + y ^ 2) -
      (a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) -
      ((l - a) * x - b * y) ^ 2 =
      ((l - a) * (l - c) - b ^ 2) * y ^ 2 := by ring
  rw [hp] at hdiff
  linarith


set_option maxHeartbeats 2000000 in
-- 本题局部代数定义与不等式推导较多，需提高心跳上限以在默认限制内完成化简。
theorem p8_proof : p8_stmt := by
  intro a b c ha hb hc hDelta
  let s : ℝ := a + c
  let Delta : ℝ := a * c - b ^ 2
  let D : ℝ := (a - c) ^ 2 + 4 * b ^ 2
  let d : ℝ := Real.sqrt D
  let lmin : ℝ := (s - d) / 2
  let lmax : ℝ := (s + d) / 2
  let muMax : ℝ := (s + d) / (2 * Delta)
  let muMin : ℝ := (s - d) / (2 * Delta)
  have hDelta_pos : 0 < Delta := by dsimp [Delta]; exact hDelta
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hD_nonneg : 0 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (a - c), hb]
  have hD_pos : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (a - c), hb]
  have hd_eq : d ^ 2 = D := by
    dsimp [d]
    exact Real.sq_sqrt hD_nonneg
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    exact Real.sqrt_nonneg D
  have hsD : s ^ 2 - D = 4 * Delta := by
    dsimp [s, D, Delta]
    ring
  have hd2_lt_s2 : d ^ 2 < s ^ 2 := by nlinarith [hd_eq, hsD, hDelta_pos, hs_pos]
  have hd_lt_s : d < s := by
    have h := sq_lt_sq.mp hd2_lt_s2
    simpa [abs_of_nonneg hd_nonneg, abs_of_pos hs_pos] using h
  have hDgt_ac2 : (a - c) ^ 2 < D := by
    dsimp [D]
    nlinarith [hb]
  have hd_gt_abs : |a - c| < d := by
    have h2 : (a - c) ^ 2 < d ^ 2 := by rw [hd_eq]; exact hDgt_ac2
    have h := sq_lt_sq.mp h2
    simpa [abs_of_nonneg hd_nonneg] using h
  have hlmin_pos : 0 < lmin := by dsimp [lmin]; nlinarith [hd_lt_s]
  have hlmax_pos : 0 < lmax := by dsimp [lmax]; linarith [hs_pos, hd_nonneg]
  have hlmin_root : lmin ^ 2 - s * lmin + Delta = 0 := by
    dsimp [lmin]
    nlinarith [hd_eq, hsD]
  have hlmax_root : lmax ^ 2 - s * lmax + Delta = 0 := by
    dsimp [lmax]
    nlinarith [hd_eq, hsD]
  have hlmin_root' : lmin ^ 2 - (a + c) * lmin + (a * c - b ^ 2) = 0 := by
    simpa [s, Delta] using hlmin_root
  have hlmax_root' : lmax ^ 2 - (a + c) * lmax + (a * c - b ^ 2) = 0 := by
    simpa [s, Delta] using hlmax_root
  have hlmin_a : a - lmin > 0 := by
    dsimp [lmin, s]
    nlinarith [hd_gt_abs, neg_abs_le (a - c), le_abs_self (a - c)]
  have hlmin_c : c - lmin > 0 := by
    dsimp [lmin, s]
    nlinarith [hd_gt_abs, neg_abs_le (a - c), le_abs_self (a - c)]
  have hlmax_a : lmax - a > 0 := by
    dsimp [lmax, s]
    nlinarith [hd_gt_abs, neg_abs_le (a - c), le_abs_self (a - c)]
  have hlmax_c : lmax - c > 0 := by
    dsimp [lmax, s]
    nlinarith [hd_gt_abs, neg_abs_le (a - c), le_abs_self (a - c)]
  have hlmin_lmax : lmin * lmax = Delta := by
    dsimp [lmin, lmax]
    nlinarith [hd_eq, hsD]
  have hlmin_muMax : lmin * muMax = 1 := by
    dsimp [lmin, muMax]
    field_simp [ne_of_gt hDelta_pos]
    nlinarith [hd_eq, hsD]
  have hlmax_muMin : lmax * muMin = 1 := by
    dsimp [lmax, muMin]
    field_simp [ne_of_gt hDelta_pos]
    nlinarith [hd_eq, hsD]
  have hmuMax_eq : muMax = 1 / lmin := by
    field_simp [ne_of_gt hlmin_pos]
    linarith [hlmin_muMax]
  have hmuMin_eq : muMin = 1 / lmax := by
    field_simp [ne_of_gt hlmax_pos]
    linarith [hlmax_muMin]
  -- bounds for all points
  have hbounds : ∀ p ∈ ellipse8 a b c,
      muMin ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ muMax := by
    intro p hp
    have hQeq : a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 = 1 := by
      simpa [ellipse8] using hp
    let R : ℝ := p.1 ^ 2 + p.2 ^ 2
    have hlow_factor := quad_low_factor (x := p.1) (y := p.2) hlmin_root'
    have hhigh_factor := quad_high_factor (x := p.1) (y := p.2) hlmax_root'
    have hlow_sq_nonneg : 0 ≤ ((a - lmin) * p.1 + b * p.2) ^ 2 := sq_nonneg _
    have hhigh_sq_nonneg : 0 ≤ ((lmax - a) * p.1 - b * p.2) ^ 2 := sq_nonneg _
    have hlow_nonneg : 0 ≤ a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 -
        lmin * R := by
      by_contra hneg
      have hneg' : a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 -
          lmin * R < 0 := lt_of_not_ge hneg
      have hprodneg : (a - lmin) * (a * p.1 ^ 2 + 2 * b * p.1 * p.2 +
          c * p.2 ^ 2 - lmin * R) < 0 := mul_neg_of_pos_of_neg hlmin_a hneg'
      rw [hlow_factor] at hprodneg
      linarith
    have hhigh_nonneg : 0 ≤ lmax * R -
        (a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) := by
      by_contra hneg
      have hneg' : lmax * R - (a * p.1 ^ 2 + 2 * b * p.1 * p.2 +
          c * p.2 ^ 2) < 0 := lt_of_not_ge hneg
      have hprodneg : (lmax - a) * (lmax * R - (a * p.1 ^ 2 +
          2 * b * p.1 * p.2 + c * p.2 ^ 2)) < 0 := mul_neg_of_pos_of_neg hlmax_a hneg'
      rw [hhigh_factor] at hprodneg
      linarith
    have hlow_R : lmin * R ≤ 1 := by
      rw [hQeq] at hlow_nonneg
      exact sub_nonneg.mp hlow_nonneg
    have hhigh_R : 1 ≤ lmax * R := by
      rw [hQeq] at hhigh_nonneg
      exact sub_nonneg.mp hhigh_nonneg
    constructor
    · have hRge : 1 / lmax ≤ R := by
        rw [div_le_iff₀ hlmax_pos]
        simpa [mul_comm] using hhigh_R
      rwa [hmuMin_eq]
    · have hRle : R ≤ 1 / lmin := by
        rw [le_div_iff₀ hlmin_pos]
        simpa [mul_comm] using hlow_R
      rwa [hmuMax_eq]
  have hmax_bound : ∀ p ∈ ellipse8 a b c, distOrigin8 p ≤ maxDist8 a b c := by
    intro p hp
    have hleR : p.1 ^ 2 + p.2 ^ 2 ≤ muMax := (hbounds p hp).2
    have hle' : p.1 ^ 2 + p.2 ^ 2 ≤
        (a + c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) / (2 * (a * c - b ^ 2)) := by
      simpa [muMax, s, Delta, d, D] using hleR
    dsimp [distOrigin8, maxDist8]
    exact Real.sqrt_le_sqrt hle'
  have hmin_bound : ∀ p ∈ ellipse8 a b c, minDist8 a b c ≤ distOrigin8 p := by
    intro p hp
    have hgeR : muMin ≤ p.1 ^ 2 + p.2 ^ 2 := (hbounds p hp).1
    have hge' : (a + c - Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) /
        (2 * (a * c - b ^ 2)) ≤ p.1 ^ 2 + p.2 ^ 2 := by
      simpa [muMin, s, Delta, d, D] using hgeR
    dsimp [distOrigin8, minDist8]
    exact Real.sqrt_le_sqrt hge'
  have hattain : ∀ l : ℝ, l ^ 2 - (a + c) * l + (a * c - b ^ 2) = 0 → 0 < l →
      ∃ p ∈ ellipse8 a b c, distOrigin8 p = Real.sqrt (1 / l) := by
    intro l hlroot hlpos
    let Rv : ℝ := b ^ 2 + (l - a) ^ 2
    let Qv : ℝ := a * b ^ 2 + 2 * b * b * (l - a) + c * (l - a) ^ 2
    have hRv_pos : 0 < Rv := by
      dsimp [Rv]
      nlinarith [sq_pos_of_pos hb, sq_nonneg (l - a)]
    have hQv_eq : Qv = l * Rv := by dsimp [Qv, Rv]; exact eig_val_eq hlroot
    have hQv_pos : 0 < Qv := by rw [hQv_eq]; exact mul_pos hlpos hRv_pos
    let t : ℝ := (Real.sqrt Qv)⁻¹
    have hsqrt_pos : 0 < Real.sqrt Qv := Real.sqrt_pos_of_pos hQv_pos
    have ht_sqrt : t * Real.sqrt Qv = 1 := by
      dsimp [t]
      exact inv_mul_cancel₀ (ne_of_gt hsqrt_pos)
    have hsqrt_sq : Real.sqrt Qv ^ 2 = Qv := Real.sq_sqrt hQv_pos.le
    have ht2Q : t ^ 2 * Qv = 1 := by
      rw [← hsqrt_sq]
      calc t ^ 2 * Real.sqrt Qv ^ 2 = (t * Real.sqrt Qv) ^ 2 := by ring
        _ = 1 := by rw [ht_sqrt]; norm_num
    let p : ℝ × ℝ := (t * b, t * (l - a))
    have hQp : a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 = 1 := by
      dsimp [p]
      have hcalc : a * (t * b) ^ 2 + 2 * b * (t * b) * (t * (l - a)) +
          c * (t * (l - a)) ^ 2 = t ^ 2 * Qv := by
        dsimp [Qv]
        ring
      rw [hcalc, ht2Q]
    have hRp : p.1 ^ 2 + p.2 ^ 2 = 1 / l := by
      dsimp [p]
      have hcalc : (t * b) ^ 2 + (t * (l - a)) ^ 2 = t ^ 2 * Rv := by
        dsimp [Rv]
        ring
      rw [hcalc]
      have hmull : (t ^ 2 * Rv) * l = 1 := by
        calc (t ^ 2 * Rv) * l = t ^ 2 * (l * Rv) := by ring
          _ = t ^ 2 * Qv := by rw [← hQv_eq]
          _ = 1 := ht2Q
      rw [eq_div_iff (ne_of_gt hlpos)]
      exact hmull
    refine ⟨p, ?_, ?_⟩
    · simp only [ellipse8, mem_ofPred_eq]
      exact hQp
    · dsimp [distOrigin8]
      rw [hRp]
  obtain ⟨pmax, hpmaxE, hpmaxD⟩ := hattain lmin hlmin_root' hlmin_pos
  obtain ⟨pmin, hpminE, hpminD⟩ := hattain lmax hlmax_root' hlmax_pos
  have hpmaxEq : Real.sqrt (1 / lmin) = maxDist8 a b c := by
    rw [← hmuMax_eq]
    dsimp [maxDist8, muMax, s, Delta, d, D]
  have hpminEq : Real.sqrt (1 / lmax) = minDist8 a b c := by
    rw [← hmuMin_eq]
    dsimp [minDist8, muMin, s, Delta, d, D]
  exact ⟨hmax_bound, ⟨pmax, hpmaxE, by rw [hpmaxD, hpmaxEq]⟩,
    hmin_bound, ⟨pmin, hpminE, by rw [hpminD, hpminEq]⟩⟩

theorem p8 : p8_stmt := p8_proof

end

end awesome_exams.ma102a.final.y2022_spring.p8
