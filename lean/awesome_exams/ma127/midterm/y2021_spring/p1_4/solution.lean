module

public import awesome_exams.ma127.midterm.y2021_spring.p1_4.statement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_4

@[expose] public section

open Filter MeasureTheory
open scoped Topology Interval

private lemma hasDerivAt_comp_add {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    HasDerivAt (fun s : ℝ => f (s + c)) (deriv f (x + c)) x := by
  have h1 : HasDerivAt (fun s : ℝ => s + c) 1 x := by
    simpa using (hasDerivAt_id x).add_const c
  have h2 : HasDerivAt f (deriv f (x + c)) (x + c) := (hf (x + c)).hasDerivAt
  have h := h2.comp x h1
  convert h using 1
  · simp [Function.comp_def]
  · ring

private lemma hasDerivAt_comp_sub {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    HasDerivAt (fun s : ℝ => f (s - c)) (deriv f (x - c)) x := by
  have h1 : HasDerivAt (fun s : ℝ => s - c) 1 x := by
    simpa using (hasDerivAt_id x).sub_const c
  have h2 : HasDerivAt f (deriv f (x - c)) (x - c) := (hf (x - c)).hasDerivAt
  have h := h2.comp x h1
  convert h using 1
  · simp [Function.comp_def]
  · ring

private lemma hasDerivAt_comp_add_left {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    HasDerivAt (fun s : ℝ => f (c + s)) (deriv f (c + x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => c + s) 1 x := by
    simpa using (hasDerivAt_id x).const_add c
  have h2 : HasDerivAt f (deriv f (c + x)) (c + x) := (hf (c + x)).hasDerivAt
  have h := h2.comp x h1
  convert h using 1
  · simp [Function.comp_def]
  · ring

private lemma hasDerivAt_comp_sub_left {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    HasDerivAt (fun s : ℝ => f (c - s)) (-deriv f (c - x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => c - s) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub c
  have h2 : HasDerivAt f (deriv f (c - x)) (c - x) := (hf (c - x)).hasDerivAt
  have h := h2.comp x h1
  convert h using 1
  · simp [Function.comp_def]
  · ring

private lemma integral_shift_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x y : ℝ) :
    ∫ u in (x - y)..(x + y), ψ u =
      (∫ u in (0 : ℝ)..(x + y), ψ u) - (∫ u in (0 : ℝ)..(x - y), ψ u) := by
  have hcont : Continuous ψ := hψ.continuous
  have h1 : IntervalIntegrable ψ volume 0 (x + y) := hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable ψ volume 0 (x - y) := hcont.intervalIntegrable _ _
  exact (intervalIntegral.integral_interval_sub_left h1 h2).symm

private lemma hasDerivAt_G {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ u in (0 : ℝ)..s, ψ u) (ψ t) t := by
  have hcont : Continuous ψ := hψ.continuous
  have hint : IntervalIntegrable ψ volume 0 t := hcont.intervalIntegrable _ _
  have hmeas : StronglyMeasurableAtFilter ψ (𝓝 t) volume :=
    hcont.stronglyMeasurableAtFilter volume (𝓝 t)
  have hct : ContinuousAt ψ t := hcont.continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t) hint hmeas hct

private lemma deriv14_y {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (y : ℝ) :
    ∀ s : ℝ, deriv (fun t : ℝ => f14 φ ψ t y) s =
      deriv φ (s + y) + deriv φ (s - y) + ψ (s + y) - ψ (s - y) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let G : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, ψ u
  have hG : ∀ t : ℝ, HasDerivAt G (ψ t) t := fun t => hasDerivAt_G hψ t
  have hGd : Differentiable ℝ G := fun t => (hG t).differentiableAt
  have hGderiv : deriv G = ψ := funext fun t => (hG t).deriv
  have hfun : (fun t : ℝ => f14 φ ψ t y) =
      fun t : ℝ => φ (t + y) + φ (t - y) + G (t + y) - G (t - y) := by
    funext t
    simp only [f14]
    dsimp [G]
    rw [integral_shift_eq hψ t y]
    ring
  intro s
  have hφ1 := hasDerivAt_comp_add hφd y s
  have hφ2 := hasDerivAt_comp_sub hφd y s
  have hG1 : HasDerivAt (fun t : ℝ => G (t + y)) (ψ (s + y)) s := by
    have h := hasDerivAt_comp_add hGd y s
    simpa [hGderiv] using h
  have hG2 : HasDerivAt (fun t : ℝ => G (t - y)) (ψ (s - y)) s := by
    have h := hasDerivAt_comp_sub hGd y s
    simpa [hGderiv] using h
  have hcomb : HasDerivAt
      (fun t : ℝ => φ (t + y) + φ (t - y) + G (t + y) - G (t - y))
      (deriv φ (s + y) + deriv φ (s - y) + ψ (s + y) - ψ (s - y)) s :=
    ((hφ1.add hφ2).add hG1).sub hG2
  rw [← hfun] at hcomb
  exact hcomb.deriv

private lemma deriv14_x {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    ∀ s : ℝ, deriv (fun t : ℝ => f14 φ ψ x t) s =
      deriv φ (x + s) - deriv φ (x - s) + ψ (x + s) + ψ (x - s) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let G : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, ψ u
  have hG : ∀ t : ℝ, HasDerivAt G (ψ t) t := fun t => hasDerivAt_G hψ t
  have hGd : Differentiable ℝ G := fun t => (hG t).differentiableAt
  have hGderiv : deriv G = ψ := funext fun t => (hG t).deriv
  have hfun : (fun t : ℝ => f14 φ ψ x t) =
      fun t : ℝ => φ (x + t) + φ (x - t) + G (x + t) - G (x - t) := by
    funext t
    simp only [f14]
    dsimp [G]
    rw [integral_shift_eq hψ x t]
    ring
  intro s
  have hφ1 := hasDerivAt_comp_add_left hφd x s
  have hφ2' : HasDerivAt (fun t : ℝ => φ (x - t)) (-deriv φ (x - s)) s :=
    hasDerivAt_comp_sub_left hφd x s
  have hG1 : HasDerivAt (fun t : ℝ => G (x + t)) (ψ (x + s)) s := by
    have h := hasDerivAt_comp_add_left hGd x s
    simpa [hGderiv] using h
  have hG2 : HasDerivAt (fun t : ℝ => G (x - t)) (-ψ (x - s)) s := by
    have h := hasDerivAt_comp_sub_left hGd x s
    simpa [hGderiv] using h
  have hcomb : HasDerivAt
      (fun t : ℝ => φ (x + t) + φ (x - t) + G (x + t) - G (x - t))
      (deriv φ (x + s) - deriv φ (x - s) + ψ (x + s) + ψ (x - s)) s := by
    have h1 : HasDerivAt (fun t : ℝ => φ (x + t) + φ (x - t))
        (deriv φ (x + s) + (-deriv φ (x - s))) s := hφ1.add hφ2'
    have h2 : HasDerivAt (fun t : ℝ => G (x + t) - G (x - t))
        (ψ (x + s) - (-ψ (x - s))) s := hG1.sub hG2
    have h3 := h1.add h2
    convert h3 using 1
    · funext t
      simp only [Pi.add_apply]
      ring
    · ring
  rw [← hfun] at hcomb
  exact hcomb.deriv

theorem p1_4 : p1_4_stmt := by
  intro φ ψ hφ hψ x y
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hφ'd : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hdy := deriv14_y hφ hψ y
  have hfun_y : (fun s : ℝ => deriv (fun t : ℝ => f14 φ ψ t y) s) =
      fun s : ℝ => deriv φ (s + y) + deriv φ (s - y) + ψ (s + y) - ψ (s - y) :=
    funext hdy
  rw [hfun_y]
  have h1 := hasDerivAt_comp_add hφ'd y x
  have h2 := hasDerivAt_comp_sub hφ'd y x
  have h3 := hasDerivAt_comp_add hψd y x
  have h4 := hasDerivAt_comp_sub hψd y x
  have hder_y : deriv (fun s : ℝ =>
      deriv φ (s + y) + deriv φ (s - y) + ψ (s + y) - ψ (s - y)) x =
      deriv (deriv φ) (x + y) + deriv (deriv φ) (x - y) + deriv ψ (x + y) -
        deriv ψ (x - y) := by
    have hcomb : HasDerivAt
        (fun s : ℝ => deriv φ (s + y) + deriv φ (s - y) + ψ (s + y) - ψ (s - y))
        (deriv (deriv φ) (x + y) + deriv (deriv φ) (x - y) + deriv ψ (x + y) -
          deriv ψ (x - y)) x :=
      ((h1.add h2).add h3).sub h4
    exact hcomb.deriv
  rw [hder_y]
  have hdx := deriv14_x hφ hψ x
  have hfun_x : (fun s : ℝ => deriv (fun t : ℝ => f14 φ ψ x t) s) =
      fun s : ℝ => deriv φ (x + s) - deriv φ (x - s) + ψ (x + s) + ψ (x - s) :=
    funext hdx
  rw [hfun_x]
  have g1 := hasDerivAt_comp_add_left hφ'd x y
  have g2' : HasDerivAt (fun s : ℝ => deriv φ (x - s)) (-deriv (deriv φ) (x - y)) y :=
    hasDerivAt_comp_sub_left hφ'd x y
  have g3 := hasDerivAt_comp_add_left hψd x y
  have g4 := hasDerivAt_comp_sub_left hψd x y
  have hder_x : deriv (fun s : ℝ =>
      deriv φ (x + s) - deriv φ (x - s) + ψ (x + s) + ψ (x - s)) y =
      deriv (deriv φ) (x + y) + deriv (deriv φ) (x - y) + deriv ψ (x + y) -
        deriv ψ (x - y) := by
    have h1 : HasDerivAt (fun s : ℝ => deriv φ (x + s) - deriv φ (x - s))
        (deriv (deriv φ) (x + y) - (-deriv (deriv φ) (x - y))) y := g1.sub g2'
    have h2 : HasDerivAt (fun s : ℝ => ψ (x + s) + ψ (x - s))
        (deriv ψ (x + y) + (-deriv ψ (x - y))) y := g3.add g4
    have h3 := h1.add h2
    have h3d := h3.deriv
    have hfun_eq : ((fun s : ℝ => deriv φ (x + s) - deriv φ (x - s)) +
        fun s : ℝ => ψ (x + s) + ψ (x - s)) =
        fun s : ℝ => deriv φ (x + s) - deriv φ (x - s) + ψ (x + s) + ψ (x - s) := by
      funext s
      simp only [Pi.add_apply]
      ring
    rw [hfun_eq] at h3d
    rw [h3d]
    ring
  rw [hder_x]

end

end awesome_exams.ma127.midterm.y2021_spring.p1_4
