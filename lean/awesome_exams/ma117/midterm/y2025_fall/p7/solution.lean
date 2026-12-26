module

public import awesome_exams.ma117.midterm.y2025_fall.p7.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Separation.CompletelyRegular

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2025_fall.p7

public section

private lemma f7_zero (a b : ℝ) : f7 a b 0 = a := by
  unfold f7
  norm_num

private lemma tendsto_f7_right (a b : ℝ) :
    Tendsto (f7 a b) (𝓝[>] (0 : ℝ)) (𝓝 9) := by
  have hcont3 : ContinuousAt (fun x : ℝ => 3 * x) 0 := by fun_prop
  have h3x : Tendsto (fun x : ℝ => 3 * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hcont3.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa using h
  have h3x_ne : Tendsto (fun x : ℝ => 3 * x) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ => 3 * x) h3x ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
    have hxpos : 0 < x := hx
    have hxne : x ≠ 0 := ne_of_gt hxpos
    simp [hxne]
  have hsin : Tendsto (fun x : ℝ => Real.sin (3 * x) / (3 * x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := Real.tendsto_sin_div_nhdsNE_zero.comp h3x_ne
    simpa [Function.comp_def] using h
  have hsq : Tendsto (fun x : ℝ => (Real.sin (3 * x) / (3 * x)) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 1) := by
    have h := hsin.pow 2
    simpa using h
  have hdenT : Tendsto (fun x : ℝ => 1 + 4 * x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : ContinuousAt (fun x : ℝ => 1 + 4 * x) 0 := by fun_prop
    have h' := h.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa using h'
  have hfrac : Tendsto (fun x : ℝ => 9 / (1 + 4 * x)) (𝓝[>] (0 : ℝ)) (𝓝 9) := by
    have h := (tendsto_const_nhds (x := (9 : ℝ))).div hdenT (by norm_num : (1 : ℝ) ≠ 0)
    have hfun : ((fun _ : ℝ => (9 : ℝ)) / fun x : ℝ => 1 + 4 * x) =
        fun x : ℝ => 9 / (1 + 4 * x) := by
      funext x
      simp [Pi.div_apply]
    rw [hfun] at h
    simpa using h
  have hprod : Tendsto (fun x : ℝ =>
      (Real.sin (3 * x) / (3 * x)) ^ 2 * (9 / (1 + 4 * x))) (𝓝[>] (0 : ℝ)) (𝓝 9) := by
    have h := hsq.mul hfrac
    simpa [Pi.mul_apply] using h
  have hfact : f7 a b =ᶠ[𝓝[>] (0 : ℝ)] fun x : ℝ =>
      (Real.sin (3 * x) / (3 * x)) ^ 2 * (9 / (1 + 4 * x)) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
    have hxpos : 0 < x := hx
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have h3xne : 3 * x ≠ 0 := by positivity
    have h1x : 1 + 4 * x ≠ 0 := by positivity
    unfold f7
    rw [ite_eq_left hxpos]
    field_simp [hxne, h3xne, h1x]
    ring
  exact (tendsto_congr' hfact).mpr hprod

private lemma tendsto_f7_left_ne_zero {a b : ℝ} (hb : b ≠ 0) :
    Tendsto (f7 a b) (𝓝[<] (0 : ℝ)) (𝓝 (-1 / (2 * b))) := by
  have hxlt : ∀ᶠ x in 𝓝[<] (0 : ℝ), x < 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (0 : ℝ))] with x hx
    exact hx
  have hxgt : ∀ᶠ x in 𝓝[<] (0 : ℝ), (-1 / 2 : ℝ) < x :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))
  have heq : f7 a b =ᶠ[𝓝[<] (0 : ℝ)] fun x : ℝ =>
      -1 / (b * (Real.sqrt (1 + 2 * x) + 1 + x)) := by
    filter_upwards [hxlt, hxgt] with x hx0 hxm
    have hxneg : x < 0 := hx0
    have hxnot0 : x ≠ 0 := by linarith
    have hx1 : (0 : ℝ) < 1 + 2 * x := by linarith
    have hconj : Real.sqrt (1 + 2 * x) + 1 + x ≠ 0 := by
      have hsqrt_pos : 0 < Real.sqrt (1 + 2 * x) := Real.sqrt_pos.mpr hx1
      have hlin : (0 : ℝ) < 1 + x := by linarith
      linarith
    unfold f7
    rw [ite_eq_right (by linarith : ¬ (0 < x)), ite_eq_right hxnot0, abs_of_pos hx1]
    field_simp [hb, pow_ne_zero 2 hxnot0, hconj]
    have hs : (Real.sqrt (1 + 2 * x)) ^ 2 = 1 + 2 * x := Real.sq_sqrt (le_of_lt hx1)
    nlinarith [hs]
  have hden_cont : ContinuousAt (fun x : ℝ => b * (Real.sqrt (1 + 2 * x) + 1 + x)) 0 := by
    have h1 : ContinuousAt (fun x : ℝ => Real.sqrt (1 + 2 * x)) 0 := by fun_prop
    have h2 : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
    have hsum := h1.add h2
    have hfun : ((fun x : ℝ => Real.sqrt (1 + 2 * x)) + fun x : ℝ => 1 + x) =
        fun x : ℝ => Real.sqrt (1 + 2 * x) + 1 + x := by
      funext x
      simp [Pi.add_apply]
      ring
    rw [hfun] at hsum
    exact hsum.const_mul b
  have hbval : b * (Real.sqrt (1 + 2 * (0 : ℝ)) + 1 + 0) ≠ 0 := by
    have hsqrt1 : Real.sqrt (1 + 2 * (0 : ℝ)) = 1 := by
      norm_num [Real.sqrt_one]
    rw [hsqrt1]
    simpa using mul_ne_zero hb (by norm_num : (2 : ℝ) ≠ 0)
  have hdiv_cont : ContinuousAt (fun x : ℝ => -1 / (b * (Real.sqrt (1 + 2 * x) + 1 + x)))
      0 := by
    have h := (continuousAt_const : ContinuousAt (fun _ : ℝ => (-1 : ℝ)) 0).div hden_cont hbval
    have hfun : ((fun _ : ℝ => (-1 : ℝ)) / fun x : ℝ => b * (Real.sqrt (1 + 2 * x) + 1 + x)) =
        fun x : ℝ => -1 / (b * (Real.sqrt (1 + 2 * x) + 1 + x)) := by
      funext x
      simp [Pi.div_apply]
    rw [hfun] at h
    exact h
  have hgT : Tendsto (fun x : ℝ => -1 / (b * (Real.sqrt (1 + 2 * x) + 1 + x)))
      (𝓝[<] (0 : ℝ)) (𝓝 (-1 / (2 * b))) := by
    have hcontT : Tendsto (fun x : ℝ => -1 / (b * (Real.sqrt (1 + 2 * x) + 1 + x)))
        (𝓝 (0 : ℝ)) (𝓝 ((-1) / (b * (Real.sqrt (1 + 2 * (0 : ℝ)) + 1 + 0)))) := hdiv_cont
    have h := hcontT.mono_left
      (show 𝓝[<] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    convert h using 1
    have hsqrt1 : Real.sqrt (1 + 2 * (0 : ℝ)) = 1 := by
      norm_num [Real.sqrt_one]
    rw [hsqrt1]
    norm_num
    field_simp [hb]
  exact (tendsto_congr' heq).mpr hgT

private lemma tendsto_f7_left_zero (a : ℝ) :
    Tendsto (f7 a 0) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  have heq : f7 a 0 =ᶠ[𝓝[<] (0 : ℝ)] fun _ : ℝ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (0 : ℝ))] with x hx
    have hxneg : x < 0 := hx
    have hxnot0 : x ≠ 0 := by linarith
    unfold f7
    rw [ite_eq_right (by linarith : ¬ (0 < x)), ite_eq_right hxnot0]
    simp
  exact (tendsto_congr' heq).mpr tendsto_const_nhds

theorem p7 : p7_stmt := by
  intro a b
  constructor
  · intro hcont
    have hf0 : f7 a b 0 = a := f7_zero a b
    have hcontT : Tendsto (f7 a b) (𝓝 (0 : ℝ)) (𝓝 a) := by
      have h : Tendsto (f7 a b) (𝓝 (0 : ℝ)) (𝓝 (f7 a b 0)) := hcont
      simpa [hf0] using h
    have hR : Tendsto (f7 a b) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
      hcontT.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    have ha : a = 9 := tendsto_nhds_unique hR (tendsto_f7_right a b)
    have hL : Tendsto (f7 a b) (𝓝[<] (0 : ℝ)) (𝓝 a) :=
      hcontT.mono_left (show 𝓝[<] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    have hb_eq : b = -1 / 18 := by
      by_cases hb : b = 0
      · have hL0 : Tendsto (f7 a b) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
          simpa [hb] using tendsto_f7_left_zero a
        have hzero : a = 0 := tendsto_nhds_unique hL hL0
        have hc : (9 : ℝ) = 0 := by rw [← ha, hzero]
        norm_num at hc
      · have hLb : Tendsto (f7 a b) (𝓝[<] (0 : ℝ)) (𝓝 (-1 / (2 * b))) :=
          tendsto_f7_left_ne_zero hb
        have hval : a = -1 / (2 * b) := tendsto_nhds_unique hL hLb
        rw [ha] at hval
        field_simp [hb] at hval
        linarith
    exact ⟨ha, hb_eq⟩
  · intro h
    rw [h.1, h.2]
    refine continuousAt_iff_continuous_left'_right'.mpr ?_
    constructor
    · have hleft : Tendsto (f7 9 (-1 / 18)) (𝓝[<] (0 : ℝ)) (𝓝 9) := by
        have h := tendsto_f7_left_ne_zero (a := 9) (b := -1 / 18)
          (by norm_num : (-1 / 18 : ℝ) ≠ 0)
        convert h using 1
        norm_num
      have hf0 : f7 9 (-1 / 18) 0 = 9 := f7_zero 9 (-1 / 18)
      simpa [ContinuousWithinAt, hf0] using hleft
    · have hright : Tendsto (f7 9 (-1 / 18)) (𝓝[>] (0 : ℝ)) (𝓝 9) :=
        tendsto_f7_right 9 (-1 / 18)
      have hf0 : f7 9 (-1 / 18) 0 = 9 := f7_zero 9 (-1 / 18)
      simpa [ContinuousWithinAt, hf0] using hright

end

end awesome_exams.ma117.midterm.y2025_fall.p7
