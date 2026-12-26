module

public import awesome_exams.ma102a.final.y2022_spring.p5.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p5

open MeasureTheory Filter Set
open scoped Topology

public section

/-! # 第 5 题解答 -/

private lemma disk5_eq_closedBall (r : ℝ) (hr : 0 ≤ r) :
    disk5 r = Metric.closedBall (0 : ℂ) r := by
  ext z
  rw [disk5, Metric.mem_closedBall, dist_eq_norm]
  simp only [sub_zero, mem_ofPred_eq]
  constructor
  · intro h
    have hnormSq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by rw [hnormSq]; exact h
    have hsqrt : Real.sqrt (‖z‖ ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq hr] at hsqrt
  · intro h
    have hnormSq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [← hnormSq]
    exact pow_le_pow_left₀ (norm_nonneg z) h 2

private lemma real_volume_disk5 (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (disk5 r) = Real.pi * r ^ 2 := by
  change (volume (disk5 r)).toReal = Real.pi * r ^ 2
  rw [disk5_eq_closedBall r hr, Complex.volume_closedBall]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  simp [NNReal.coe_real_pi]
  ring

private lemma norm_pt5 (a b : ℝ) : ‖pt5 a b‖ = A5 a b := by
  rw [A5, Complex.norm_def]
  congr 1
  simp [pt5, Complex.normSq_apply]
  ring


private lemma isCompact_disk5 (r : ℝ) (hr : 0 ≤ r) : IsCompact (disk5 r) := by
  rw [disk5_eq_closedBall r hr]
  exact isCompact_closedBall (0 : ℂ) r

private lemma zero_mem_disk5 (r : ℝ) : (0 : ℂ) ∈ disk5 r := by
  have h : (0 : ℝ) ≤ r ^ 2 := sq_nonneg r
  simpa only [disk5, mem_ofPred_eq, Complex.zero_re, Complex.zero_im,
    zero_pow two_ne_zero, zero_add] using h

private lemma norm_le_r_of_mem_disk5 {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : z ∈ disk5 r) : ‖z‖ ≤ r := by
  rw [disk5_eq_closedBall r hr, Metric.mem_closedBall, dist_eq_norm] at hz
  simpa using hz

private lemma norm_sub_pt5_bounds {r a b : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ disk5 r) :
    A5 a b - r ≤ ‖z - pt5 a b‖ ∧ ‖z - pt5 a b‖ ≤ A5 a b + r := by
  have hznorm := norm_le_r_of_mem_disk5 hr hz
  have hpnorm : ‖pt5 a b‖ = A5 a b := norm_pt5 a b
  constructor
  · have htri : ‖pt5 a b‖ ≤ ‖pt5 a b - z‖ + ‖z‖ := by
      have h := norm_add_le (pt5 a b - z) z
      have hsum : (pt5 a b - z) + z = pt5 a b := by ring
      rwa [hsum] at h
    have hsym : ‖pt5 a b - z‖ = ‖z - pt5 a b‖ := norm_sub_rev _ _
    rw [hpnorm, hsym] at htri
    linarith
  · have htri : ‖z - pt5 a b‖ ≤ ‖z‖ + ‖pt5 a b‖ := norm_sub_le z (pt5 a b)
    rw [hpnorm] at htri
    linarith

lemma p5_proof : p5_stmt := by
  intro r f a b hr hAr_raw hf hf_nonneg
  have hr_nonneg : 0 ≤ r := le_of_lt hr
  have hA_gt_r : r < A5 a b := hAr_raw
  have hApos : 0 < A5 a b := lt_trans hr hA_gt_r
  have hAr : 0 < A5 a b - r := by linarith
  have hAp : 0 < A5 a b + r := by linarith
  have hcompact : IsCompact (disk5 r) := isCompact_disk5 r hr_nonneg
  have hDmeas : MeasurableSet (disk5 r) := hcompact.isClosed.measurableSet
  have hSne : (f '' disk5 r).Nonempty :=
    ⟨f 0, 0, zero_mem_disk5 r, rfl⟩
  have hbddAbove : BddAbove (f '' disk5 r) := hcompact.bddAbove_image hf
  have hbddBelow : BddBelow (f '' disk5 r) := hcompact.bddBelow_image hf
  have hm_le : ∀ z ∈ disk5 r, min5 f r ≤ f z := by
    intro z hz
    exact csInf_le hbddBelow ⟨z, hz, rfl⟩
  have hle_M : ∀ z ∈ disk5 r, f z ≤ max5 f r := by
    intro z hz
    exact le_csSup hbddAbove ⟨z, hz, rfl⟩
  have hm_nonneg : 0 ≤ min5 f r := by
    exact le_csInf hSne (by
      rintro y ⟨z, hz, rfl⟩
      exact hf_nonneg z hz)
  have hM_nonneg : 0 ≤ max5 f r := by
    have h0mem : (0 : ℂ) ∈ disk5 r := zero_mem_disk5 r
    have h0le : 0 ≤ f 0 := hf_nonneg 0 h0mem
    have h0M : f 0 ≤ max5 f r := hle_M 0 h0mem
    linarith
  -- integrand continuity and integrability
  have hden_cont : Continuous fun z : ℂ => ‖z - pt5 a b‖ :=
    (continuous_id.sub continuous_const).norm
  have hden_ne : ∀ z ∈ disk5 r, ‖z - pt5 a b‖ ≠ 0 := by
    intro z hz
    have hlow := (norm_sub_pt5_bounds (a := a) (b := b) hr_nonneg hz).1
    have hpos : 0 < ‖z - pt5 a b‖ := by linarith
    exact ne_of_gt hpos
  have hcont_int : ContinuousOn (integrand5 f a b) (disk5 r) := by
    unfold integrand5
    exact hf.div hden_cont.continuousOn hden_ne
  have hint_int : IntegrableOn (integrand5 f a b) (disk5 r) volume :=
    ContinuousOn.integrableOn_compact hcompact hcont_int
  -- volume finite
  have hvolne : volume (disk5 r) ≠ ⊤ := ne_of_lt hcompact.measure_lt_top
  -- pointwise bounds
  have hpoint_low : ∀ z ∈ disk5 r,
      min5 f r / (A5 a b + r) ≤ integrand5 f a b z := by
    intro z hz
    have hfz := hm_le z hz
    have hden := norm_sub_pt5_bounds (a := a) (b := b) hr_nonneg hz
    have hden_pos : 0 < ‖z - pt5 a b‖ := by linarith [hden.1]
    have hden_le : ‖z - pt5 a b‖ ≤ A5 a b + r := hden.2
    change min5 f r / (A5 a b + r) ≤ f z / ‖z - pt5 a b‖
    rw [div_le_div_iff₀ hAp hden_pos]
    have h1 : min5 f r * ‖z - pt5 a b‖ ≤ min5 f r * (A5 a b + r) :=
      mul_le_mul_of_nonneg_left hden_le hm_nonneg
    have h2 : min5 f r * (A5 a b + r) ≤ f z * (A5 a b + r) :=
      mul_le_mul_of_nonneg_right hfz hAp.le
    linarith
  have hpoint_up : ∀ z ∈ disk5 r,
      integrand5 f a b z ≤ max5 f r / (A5 a b - r) := by
    intro z hz
    have hfz := hle_M z hz
    have hden := norm_sub_pt5_bounds (a := a) (b := b) hr_nonneg hz
    have hden_pos : 0 < ‖z - pt5 a b‖ := by linarith [hden.1]
    have hden_ge : A5 a b - r ≤ ‖z - pt5 a b‖ := hden.1
    change f z / ‖z - pt5 a b‖ ≤ max5 f r / (A5 a b - r)
    rw [div_le_div_iff₀ hden_pos hAr]
    have h1 : f z * (A5 a b - r) ≤ max5 f r * (A5 a b - r) :=
      mul_le_mul_of_nonneg_right hfz hAr.le
    have h2 : max5 f r * (A5 a b - r) ≤ max5 f r * ‖z - pt5 a b‖ :=
      mul_le_mul_of_nonneg_left hden_ge hM_nonneg
    linarith
  have hconst_low_int : IntegrableOn
      (fun _ : ℂ => min5 f r / (A5 a b + r)) (disk5 r) volume :=
    integrableOn_const (C := min5 f r / (A5 a b + r)) hvolne
  have hconst_up_int : IntegrableOn
      (fun _ : ℂ => max5 f r / (A5 a b - r)) (disk5 r) volume :=
    integrableOn_const (C := max5 f r / (A5 a b - r)) hvolne
  have hlow_le :
      (∫ _ in disk5 r, min5 f r / (A5 a b + r)) ≤
        ∫ z in disk5 r, integrand5 f a b z :=
    setIntegral_mono_on hconst_low_int hint_int hDmeas hpoint_low
  have hle_up :
      (∫ z in disk5 r, integrand5 f a b z) ≤
        ∫ _ in disk5 r, max5 f r / (A5 a b - r) :=
    setIntegral_mono_on hint_int hconst_up_int hDmeas hpoint_up
  have hlow_val : (∫ _ in disk5 r, min5 f r / (A5 a b + r)) =
      (min5 f r / (A5 a b + r)) * (Real.pi * r ^ 2) := by
    rw [setIntegral_const, real_volume_disk5 r hr_nonneg]
    simp only [smul_eq_mul]
    ring
  have hup_val : (∫ _ in disk5 r, max5 f r / (A5 a b - r)) =
      (max5 f r / (A5 a b - r)) * (Real.pi * r ^ 2) := by
    rw [setIntegral_const, real_volume_disk5 r hr_nonneg]
    simp only [smul_eq_mul]
    ring
  constructor
  · calc min5 f r / (A5 a b + r) * Real.pi * r ^ 2
        = (min5 f r / (A5 a b + r)) * (Real.pi * r ^ 2) := by ring
      _ = ∫ _ in disk5 r, min5 f r / (A5 a b + r) := hlow_val.symm
      _ ≤ ∫ z in disk5 r, integrand5 f a b z := hlow_le
  · calc (∫ z in disk5 r, integrand5 f a b z)
        ≤ ∫ _ in disk5 r, max5 f r / (A5 a b - r) := hle_up
      _ = (max5 f r / (A5 a b - r)) * (Real.pi * r ^ 2) := hup_val
      _ = max5 f r / (A5 a b - r) * Real.pi * r ^ 2 := by ring



theorem p5 : p5_stmt := p5_proof

end

end awesome_exams.ma102a.final.y2022_spring.p5
