module

public import awesome_exams.ma101a.midterm.y2022_fall.p1.statement
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p1

open Filter
open scoped Topology

public section

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ht2 : Tendsto (fun n : ℕ => ((1 : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using ht.pow 2
  have ht3 : Tendsto (fun n : ℕ => ((1 : ℝ) / (n : ℝ)) ^ 3) atTop (𝓝 0) := by
    simpa using ht.pow 3
  have hnum :
      Tendsto (fun n : ℕ => 9 - 2 * ((1 : ℝ) / (n : ℝ)) ^ 2 + 32 * ((1 : ℝ) / (n : ℝ)) ^ 3)
        atTop (𝓝 (9 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (9 : ℝ))).sub (ht2.const_mul 2)
    have h2 := h.add (ht3.const_mul 32)
    simpa using h2
  have hden :
      Tendsto (fun n : ℕ => 2 - (1 : ℝ) / (n : ℝ) - ((1 : ℝ) / (n : ℝ)) ^ 3) atTop
        (𝓝 (2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub ht
    have h2 := h.sub ht3
    simpa using h2
  have hquot :
      Tendsto
        (fun n : ℕ =>
          (9 - 2 * ((1 : ℝ) / (n : ℝ)) ^ 2 + 32 * ((1 : ℝ) / (n : ℝ)) ^ 3) /
            (2 - (1 : ℝ) / (n : ℝ) - ((1 : ℝ) / (n : ℝ)) ^ 3))
        atTop (𝓝 ((9 : ℝ) / 2)) := by
    have h := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
    exact h
  have heq :
      (fun n : ℕ =>
          (9 * (n : ℝ) ^ 3 - 2 * (n : ℝ) + 32) / (2 * (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 1))
        =ᶠ[atTop]
      (fun n : ℕ =>
          (9 - 2 * ((1 : ℝ) / (n : ℝ)) ^ 2 + 32 * ((1 : ℝ) / (n : ℝ)) ^ 3) /
            (2 - (1 : ℝ) / (n : ℝ) - ((1 : ℝ) / (n : ℝ)) ^ 3)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hn3 : (n : ℝ) ^ 3 ≠ 0 := by positivity
    have hN2 :
        9 - 2 * ((1 : ℝ) / (n : ℝ)) ^ 2 + 32 * ((1 : ℝ) / (n : ℝ)) ^ 3
          = (9 * (n : ℝ) ^ 3 - 2 * (n : ℝ) + 32) / (n : ℝ) ^ 3 := by
      field_simp [hn0]
    have hD2 :
        2 - (1 : ℝ) / (n : ℝ) - ((1 : ℝ) / (n : ℝ)) ^ 3
          = (2 * (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 3 := by
      field_simp [hn0]
    rw [hN2, hD2, div_div_div_cancel_right₀ hn3]
  exact hquot.congr' heq.symm

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  intro a ha
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ => a + x) (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
    simpa using
      (tendsto_const_nhds.add hx :
        Tendsto (fun x : ℝ => a + x) (𝓝[≠] (0 : ℝ)) (𝓝 (a + 0)))
  have h2 : Tendsto (fun x : ℝ => a - x) (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
    simpa using
      (tendsto_const_nhds.sub hx :
        Tendsto (fun x : ℝ => a - x) (𝓝[≠] (0 : ℝ)) (𝓝 (a - 0)))
  have hs1 : Tendsto (fun x : ℝ => Real.sqrt (a + x)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt a)) :=
    (Real.continuous_sqrt.continuousAt (x := a)).tendsto.comp h1
  have hs2 : Tendsto (fun x : ℝ => Real.sqrt (a - x)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt a)) :=
    (Real.continuous_sqrt.continuousAt (x := a)).tendsto.comp h2
  have hsum :
      Tendsto (fun x : ℝ => Real.sqrt (a + x) + Real.sqrt (a - x)) (𝓝[≠] (0 : ℝ))
        (𝓝 (Real.sqrt a + Real.sqrt a)) :=
    hs1.add hs2
  have hne : Real.sqrt a + Real.sqrt a ≠ 0 := by
    have h := Real.sqrt_pos.mpr ha
    linarith
  have hdiv :
      Tendsto (fun x : ℝ => 2 / (Real.sqrt (a + x) + Real.sqrt (a - x))) (𝓝[≠] (0 : ℝ))
        (𝓝 (1 / Real.sqrt a)) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div hsum hne
    have hval : (2 : ℝ) / (Real.sqrt a + Real.sqrt a) = 1 / Real.sqrt a := by
      have hne' : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      field_simp [hne']
      ring
    rwa [hval] at h
  have heq :
      (fun x : ℝ => (Real.sqrt (a + x) - Real.sqrt (a - x)) / x)
        =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => 2 / (Real.sqrt (a + x) + Real.sqrt (a - x))) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (-a : ℝ) < 0 by linarith)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < a by linarith))] with x hx hgt hlt
    have hx0 : x ≠ 0 := by simpa using hx
    have hgt' : -a < x := hgt
    have hlt' : x < a := hlt
    have hpx : 0 < a + x := by linarith
    have hmx : 0 < a - x := by linarith
    have hs1sq : Real.sqrt (a + x) ^ 2 = a + x := Real.sq_sqrt (le_of_lt hpx)
    have hs2sq : Real.sqrt (a - x) ^ 2 = a - x := Real.sq_sqrt (le_of_lt hmx)
    have hsumpos : 0 < Real.sqrt (a + x) + Real.sqrt (a - x) := by
      have p1 : 0 < Real.sqrt (a + x) := Real.sqrt_pos.mpr hpx
      have p2 : 0 ≤ Real.sqrt (a - x) := Real.sqrt_nonneg _
      linarith
    have hsumne : Real.sqrt (a + x) + Real.sqrt (a - x) ≠ 0 := ne_of_gt hsumpos
    field_simp [hx0, hsumne]
    nlinarith [hs1sq, hs2sq]
  exact hdiv.congr' heq.symm

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h5 : Tendsto (fun x : ℝ => 5 * x) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := (tendsto_const_nhds (x := (5 : ℝ))).mul hx
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with x hx0
      have hx0' : x ≠ 0 := by simpa using hx0
      have hne : 5 * x ≠ 0 := mul_ne_zero (by norm_num) hx0'
      simpa using hne
  have hsin : Tendsto (fun x : ℝ => Real.sin (5 * x) / (5 * x)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp h5
  have hinv : Tendsto (fun x : ℝ => (Real.sin (5 * x) / (5 * x))⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := hsin.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa using h
  have hfin :
      Tendsto (fun x : ℝ => -(1 / 5) * (Real.sin (5 * x) / (5 * x))⁻¹) (𝓝[≠] (0 : ℝ))
        (𝓝 (-1 / 5)) := by
    have h := hinv.const_mul (-(1 / 5))
    convert h using 1
    norm_num
  have hsin5 : ∀ x : ℝ, Real.sin (5 * (x + Real.pi)) = -Real.sin (5 * x) := by
    intro x
    have harg : 5 * (x + Real.pi) = 5 * x + ((5 : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_nat_mul_pi]
    norm_num
  have heq :
      (fun x : ℝ => x / Real.sin (5 * (x + Real.pi)))
        =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => -(1 / 5) * (Real.sin (5 * x) / (5 * x))⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with x hx0
    have hx0' : x ≠ 0 := by simpa using hx0
    have h5x : 5 * x ≠ 0 := mul_ne_zero (by norm_num) hx0'
    rw [hsin5 x]
    by_cases hs : Real.sin (5 * x) = 0
    · rw [hs]
      simp
    · have hsne : Real.sin (5 * x) ≠ 0 := hs
      field_simp [hx0', h5x, hsne]
  exact hfin.congr' heq.symm

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  have hmain : Tendsto (fun x : ℝ => x * Real.log (1 + 1 / x)) atTop (𝓝 1) :=
    Real.tendsto_mul_log_one_add_div_atTop 1
  have heq :
      (fun x : ℝ => x * (Real.log (x + 1) - Real.log x))
        =ᶠ[atTop]
      (fun x : ℝ => x * Real.log (1 + 1 / x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hx1 : x + 1 ≠ 0 := by positivity
    have hlog : Real.log (x + 1) - Real.log x = Real.log ((x + 1) / x) := by
      rw [Real.log_div hx1 hx0]
    have hfrac : (x + 1) / x = 1 + 1 / x := by
      field_simp [hx0]
    rw [hlog, hfrac]
  exact hmain.congr' heq.symm

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  have hb : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero_norm (a := fun n : ℕ => (1 : ℝ) / (n : ℝ)) ?_ hb
  intro n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
    have hden : 0 < (n : ℝ) ^ 2 + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (le_of_lt hn), abs_of_pos hden]
    have hcos : |Real.cos (n : ℝ)| ≤ 1 := Real.abs_cos_le_one _
    rw [div_le_div_iff₀ (by positivity) hn]
    have h1 : (n : ℝ) * |Real.cos (n : ℝ)| ≤ (n : ℝ) * 1 := by gcongr
    have h2 : (n : ℝ) * |Real.cos (n : ℝ)| * (n : ℝ) ≤ (n : ℝ) * 1 * (n : ℝ) := by gcongr
    nlinarith [h2, sq_nonneg (n : ℝ)]

theorem p1_6 : p1_6_stmt := by
  unfold p1_6_stmt
  have hcont :
      ContinuousAt
        (fun x : ℝ => (x ^ 10 + x ^ 5 + 1) ^ 2 / ((x ^ 5 + 1) ^ 2 * (x ^ 10 + 2))) 1 := by
    have hnum : ContinuousAt (fun x : ℝ => (x ^ 10 + x ^ 5 + 1) ^ 2) 1 :=
      (((continuousAt_id.pow 10).add (continuousAt_id.pow 5)).add continuousAt_const).pow 2
    have hden : ContinuousAt (fun x : ℝ => (x ^ 5 + 1) ^ 2 * (x ^ 10 + 2)) 1 :=
      (((continuousAt_id.pow 5).add continuousAt_const).pow 2).mul
        ((continuousAt_id.pow 10).add continuousAt_const)
    exact hnum.div hden (by norm_num)
  have ht :
      Tendsto
        (fun x : ℝ => (x ^ 10 + x ^ 5 + 1) ^ 2 / ((x ^ 5 + 1) ^ 2 * (x ^ 10 + 2)))
        (𝓝[≠] (1 : ℝ)) (𝓝 (3 / 4)) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    convert h using 1
    norm_num
  have heq :
      (fun x : ℝ => (x ^ 30 - 2 * x ^ 15 + 1) / (x ^ 30 - 3 * x ^ 10 + 2))
        =ᶠ[𝓝[≠] (1 : ℝ)]
      (fun x : ℝ => (x ^ 10 + x ^ 5 + 1) ^ 2 / ((x ^ 5 + 1) ^ 2 * (x ^ 10 + 2))) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hpos
    have hx1 : x ≠ 1 := by simpa using hx
    have hxpos : 0 < x := hpos
    have hx5 : x ^ 5 - 1 ≠ 0 := by
      intro h
      have hx5eq : x ^ 5 = 1 := sub_eq_zero.mp h
      have hfac : (x - 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = x ^ 5 - 1 := by ring
      have hposfac : 0 < x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by positivity
      have hzero : (x - 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 0 := by
        rw [hfac, hx5eq, sub_self]
      have hxsub : x - 1 = 0 := (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hposfac)
      exact hx1 (sub_eq_zero.mp hxsub)
    have hx5p : x ^ 5 + 1 ≠ 0 := by positivity
    have hx10 : x ^ 10 + 2 ≠ 0 := by positivity
    have hnumfac : x ^ 30 - 2 * x ^ 15 + 1 = (x ^ 5 - 1) ^ 2 * (x ^ 10 + x ^ 5 + 1) ^ 2 := by
      ring
    have hdenfac : x ^ 30 - 3 * x ^ 10 + 2 = (x ^ 5 - 1) ^ 2 * (x ^ 5 + 1) ^ 2 * (x ^ 10 + 2) := by
      ring
    rw [hnumfac, hdenfac]
    field_simp [hx5, hx5p, hx10]
  exact ht.congr' heq.symm

theorem p1 : p1_stmt :=
  ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6⟩

end

end awesome_exams.ma101a.midterm.y2022_fall.p1
