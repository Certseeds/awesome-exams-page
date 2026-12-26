module

public import awesome_exams.ma102a.midterm.y2021_spring.p3.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Aesop.Main
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p3

open MeasureTheory Metric Set Real

@[expose] public section

private lemma lintegral_Ioc_ofReal {a b : ℝ} (h : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h]
  have hint : IntegrableOn f (Ioc a b) volume :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x ⟨hx.1.le, hx.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma annulus_volume (r R : ℝ) (hr : 0 ≤ r) (hR : r ≤ R) :
    volume {xz : ℝ × ℝ | r ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ∧
      Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} =
      ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
  have hk : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 * 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod]
    simp
  have hdist : ∀ xz : ℝ × ℝ,
      dist (WithLp.toLp 2 xz : WithLp 2 (ℝ × ℝ)) 0 = Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := by
    intro xz
    rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have hpre : (WithLp.toLp 2 : (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) ⁻¹'
      (closedBall 0 R \ ball 0 r) =
      {xz : ℝ × ℝ | r ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ∧
        Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} := by
    ext xz
    simp only [Set.mem_preimage, Set.mem_sdiff, mem_closedBall, mem_ball, hdist,
      Set.mem_ofPred_eq, not_lt]
    exact and_comm
  have hsub : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) r ⊆ closedBall 0 R := by
    intro x hx
    simp only [mem_ball, mem_closedBall] at hx ⊢
    linarith
  have hvol : volume (closedBall (0 : WithLp 2 (ℝ × ℝ)) R \ ball 0 r) =
      ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
    have hfin' : volume (Metric.ball (0 : WithLp 2 (ℝ × ℝ)) r) ≠ ⊤ := by
      rw [InnerProductSpace.volume_ball_of_dim_even hk, hk]
      simp [ENNReal.mul_eq_top]
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin',
      InnerProductSpace.volume_closedBall_of_dim_even hk,
      InnerProductSpace.volume_ball_of_dim_even hk, hk]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_two]
    have hr2 : 0 ≤ r ^ 2 := by positivity
    have hR2 : 0 ≤ R ^ 2 := by positivity
    have hmul : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ^ 2 * ENNReal.ofReal Real.pi =
        ENNReal.ofReal (Real.pi * a ^ 2) := by
      intro a ha
      rw [← ENNReal.ofReal_pow ha, ENNReal.ofReal_mul (by positivity), mul_comm]
    rw [hmul R (hr.trans hR), hmul r hr, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  rw [← hpre, (WithLp.volume_preserving_toLp ℝ ℝ).measure_preimage
    ((measurableSet_closedBall.diff measurableSet_ball).nullMeasurableSet), hvol]

private lemma integral_disk_part :
    (∫ x in (-1 : ℝ)..11, Real.pi * (x + 1)) = 72 * Real.pi := by
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 11,
      HasDerivAt (fun u : ℝ => Real.pi * (u ^ 2 / 2 + u)) (Real.pi * (x + 1)) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_id x)
    convert h1.const_mul Real.pi using 1
    · funext u
      simp only [Pi.add_apply, id_eq]
    · norm_num only [id_eq, Nat.cast_ofNat, pow_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) (-1) 11)]
  ring

private lemma integral_ring_part :
    (∫ x in (11 : ℝ)..15, Real.pi * (x + 1 - (x - 11) ^ 2)) = 104 / 3 * Real.pi := by
  have hderiv : ∀ x ∈ uIcc (11 : ℝ) 15,
      HasDerivAt (fun u : ℝ => Real.pi * (u ^ 2 / 2 + u - (u - 11) ^ 3 / 3))
        (Real.pi * (x + 1 - (x - 11) ^ 2)) x := by
    intro x _
    have h3 : HasDerivAt (fun u : ℝ => (u - 11) ^ 3) (3 * (x - 11) ^ 2) x := by
      have hsq := (hasDerivAt_id x).sub_const (11 : ℝ)
      convert hsq.pow 3 using 1
      · funext u
        simp
      · norm_num
    have h1 := (((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_id x)).sub
      (h3.div_const 3)
    convert h1.const_mul Real.pi using 1
    · funext u
      simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · norm_num only [id_eq, Nat.cast_ofNat, pow_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 11 15)]
  ring

theorem p3 : p3_stmt := by
  unfold p3_stmt
  have hmeas_reg : MeasurableSet region := by unfold region; measurability
  have hmeas : MeasurableSet (revolveX region) := by
    unfold revolveX
    exact hmeas_reg.preimage (by fun_prop)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let f1 : ℝ → ENNReal := (Ioc (-1 : ℝ) 11).indicator
    (fun x => ENNReal.ofReal (Real.pi * (x + 1)))
  let f2 : ℝ → ENNReal := (Ioc (11 : ℝ) 15).indicator
    (fun x => ENNReal.ofReal (Real.pi * (x + 1 - (x - 11) ^ 2)))
  have hsec : ∀ᵐ x : ℝ, volume (Prod.mk x ⁻¹' (revolveX region)) = f1 x + f2 x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ -1 by rw [ae_iff]; simp,
      show ∀ᵐ x : ℝ, x ≠ 11 by rw [ae_iff]; simp] with x hxnem1 hxne11
    have hpre_eq : Prod.mk x ⁻¹' (revolveX region) =
        {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region} := rfl
    rw [hpre_eq]
    by_cases hx1 : x ∈ Ioo (-1 : ℝ) 11
    · have hxm1 : -1 < x := hx1.1
      have hx11 : x < 11 := hx1.2
      have hx1' : 0 ≤ x + 1 := by linarith
      have hs : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hx1'
      have hset : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region} =
          {yz : ℝ × ℝ | (0 : ℝ) ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ∧
            Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ≤ Real.sqrt (x + 1)} := by
        ext yz
        simp only [Set.mem_ofPred_eq, region]
        have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
        have hr2 : Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ^ 2 = yz.1 ^ 2 + yz.2 ^ 2 :=
          Real.sq_sqrt (by positivity)
        constructor
        · rintro ⟨_, h1, h2⟩
          refine ⟨hr0, ?_⟩
          nlinarith
        · rintro ⟨_, hR⟩
          exact ⟨hr0, by nlinarith, by linarith⟩
      rw [hset, annulus_volume 0 (Real.sqrt (x + 1)) (by norm_num) hs]
      simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, sq_sqrt hx1']
      have hmem1 : x ∈ Ioc (-1 : ℝ) 11 := ⟨hxm1, hx11.le⟩
      have hmem2 : x ∉ Ioc (11 : ℝ) 15 := fun h => by linarith [h.1]
      simp only [f1, f2, Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2,
        add_zero]
    · by_cases hx2 : x ∈ Ioc (11 : ℝ) 15
      · have hx11 : 11 < x := hx2.1
        have hx15 : x ≤ 15 := hx2.2
        have hx1' : 0 ≤ x + 1 := by linarith
        have hs : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
        have hsq : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hx1'
        have hset : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region} =
            {yz : ℝ × ℝ | x - 11 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ∧
              Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ≤ Real.sqrt (x + 1)} := by
          ext yz
          simp only [Set.mem_ofPred_eq, region]
          have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
          have hr2 : Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ^ 2 = yz.1 ^ 2 + yz.2 ^ 2 :=
            Real.sq_sqrt (by positivity)
          constructor
          · rintro ⟨_, h1, h2⟩
            refine ⟨by linarith, ?_⟩
            nlinarith
          · rintro ⟨hr, hR⟩
            exact ⟨hr0, by nlinarith, by linarith⟩
        rw [hset, annulus_volume (x - 11) (Real.sqrt (x + 1)) (by linarith)
          (by nlinarith [sq_nonneg (x - 11)])]
        simp only [sq_sqrt hx1']
        have hmem1 : x ∉ Ioc (-1 : ℝ) 11 := fun h => by linarith [h.2]
        simp only [f1, f2, Set.indicator_of_mem hx2, Set.indicator_of_notMem hmem1,
          zero_add]
      · have hxout : x < -1 ∨ 15 < x := by
          by_cases hxl : x ≤ -1
          · rcases lt_or_eq_of_le hxl with hlt | heq
            · exact Or.inl hlt
            · exact absurd heq hxnem1
          · by_cases hxr : 15 < x
            · exact Or.inr hxr
            · exfalso
              by_cases hle11 : x ≤ 11
              · rcases lt_or_eq_of_le hle11 with hlt | heq
                · exact hx1 ⟨by linarith, hlt⟩
                · exact absurd heq hxne11
              · exact hx2 ⟨by linarith, by linarith⟩
        have hempty : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region} =
            ∅ := by
          ext yz
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, region]
          rintro ⟨_, h1, h2⟩
          have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
          have hr2 : Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ^ 2 = yz.1 ^ 2 + yz.2 ^ 2 :=
            Real.sq_sqrt (by positivity)
          rcases hxout with hx | hx
          · nlinarith
          · have hprod : (Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) - (x - 11)) *
                (Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) + (x - 11)) ≥ 0 := by
              apply mul_nonneg
              · linarith
              · linarith
            nlinarith [sq_nonneg (x - 11)]
        rw [hempty, measure_empty]
        have hmem1 : x ∉ Ioc (-1 : ℝ) 11 := fun h => by
          rcases hxout with hl | hr <;> linarith [h.1, h.2]
        have hmem2 : x ∉ Ioc (11 : ℝ) 15 := fun h => by
          rcases hxout with hl | hr <;> linarith [h.1, h.2]
        simp only [f1, f2, Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2,
          add_zero]
  rw [lintegral_congr_ae hsec]
  have hm1 : Measurable f1 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  have hm2 : Measurable f2 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  rw [lintegral_add_left hm1]
  have hI1 : (∫⁻ x, f1 x) = ENNReal.ofReal (72 * Real.pi) := by
    rw [show (∫⁻ x, f1 x) = ∫⁻ x in Ioc (-1 : ℝ) 11,
        ENNReal.ofReal (Real.pi * (x + 1)) from
      lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun x : ℝ => Real.pi * (x + 1)) := by fun_prop
    have hnn : ∀ x ∈ Icc (-1 : ℝ) 11, 0 ≤ Real.pi * (x + 1) := by
      intro x hx
      apply mul_nonneg Real.pi_nonneg
      linarith [hx.1]
    rw [lintegral_Ioc_ofReal (by norm_num : (-1 : ℝ) ≤ 11) hf hnn, integral_disk_part]
  have hI2 : (∫⁻ x, f2 x) = ENNReal.ofReal (104 / 3 * Real.pi) := by
    rw [show (∫⁻ x, f2 x) = ∫⁻ x in Ioc (11 : ℝ) 15,
        ENNReal.ofReal (Real.pi * (x + 1 - (x - 11) ^ 2)) from
      lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun x : ℝ => Real.pi * (x + 1 - (x - 11) ^ 2)) := by fun_prop
    have hnn : ∀ x ∈ Icc (11 : ℝ) 15, 0 ≤ Real.pi * (x + 1 - (x - 11) ^ 2) := by
      intro x hx
      apply mul_nonneg Real.pi_nonneg
      have hprod : (x - 8) * (x - 15) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
      nlinarith
    rw [lintegral_Ioc_ofReal (by norm_num : (11 : ℝ) ≤ 15) hf hnn, integral_ring_part]
  rw [hI1, hI2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end

end awesome_exams.ma102a.midterm.y2021_spring.p3
