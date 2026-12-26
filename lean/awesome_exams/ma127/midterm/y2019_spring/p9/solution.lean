module

public import awesome_exams.ma127.midterm.y2019_spring.p9.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p9

@[expose] public section

private lemma deriv_f_eq {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f {u : ℝ | u ≠ 0})
    (hPDE : ∀ x y : ℝ, y ≠ 0 →
      deriv (fun s : ℝ => f (Real.exp s * y)) x +
        y * deriv (fun t : ℝ => f (Real.exp x * t)) y = 1)
    {u : ℝ} (hu : u ≠ 0) : deriv f u = 1 / (2 * u) := by
  have hfu_diff : DifferentiableAt ℝ f u :=
    hf.differentiableAt (isOpen_ne.mem_nhds hu)
  have hcond := hPDE 0 u hu
  have hfu_has : HasDerivAt f (deriv f u) u := hfu_diff.hasDerivAt
  have hexp_has : HasDerivAt (fun s : ℝ => Real.exp s * u) u 0 := by
    simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).mul_const u
  have hcomp_has : HasDerivAt (fun s : ℝ => f (Real.exp s * u))
      (deriv f u * u) 0 := by
    have h := HasDerivAt.comp_of_eq (x := 0) hfu_has hexp_has
      (by rw [Real.exp_zero, one_mul])
    simpa [Function.comp_def] using h
  have hd1 : deriv (fun s : ℝ => f (Real.exp s * u)) 0 = deriv f u * u :=
    hcomp_has.deriv
  have hd2 : deriv (fun t : ℝ => f (Real.exp 0 * t)) u = deriv f u := by
    have hfun : (fun t : ℝ => f (Real.exp 0 * t)) = f := by
      funext t
      simp
    rw [hfun]
  rw [hd1, hd2] at hcond
  have hmul : deriv f u * (2 * u) = 1 := by
    calc
      deriv f u * (2 * u) = deriv f u * u + u * deriv f u := by ring
      _ = 1 := hcond
  rw [eq_div_iff (mul_ne_zero two_ne_zero hu)]
  exact hmul

private lemma f_pos_form {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f {u : ℝ | u ≠ 0})
    (hPDE : ∀ x y : ℝ, y ≠ 0 →
      deriv (fun s : ℝ => f (Real.exp s * y)) x +
        y * deriv (fun t : ℝ => f (Real.exp x * t)) y = 1)
    (hf1 : f 1 = 0) :
    ∀ u : ℝ, 0 < u → f u = (1 / 2) * Real.log u := by
  intro u hu
  let g : ℝ → ℝ := fun x => f x - (1 / 2) * Real.log x
  have hgdiff : DifferentiableOn ℝ g (Set.Ioi 0) := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have hf_at : DifferentiableAt ℝ f x := hf.differentiableAt (isOpen_ne.mem_nhds hxne)
    have hlog_at : DifferentiableAt ℝ (fun y : ℝ => (1 / 2) * Real.log y) x :=
      (Real.differentiableAt_log hxne).const_mul (1 / 2)
    have hg_at : DifferentiableAt ℝ g x := by
      have h := hf_at.sub hlog_at
      convert h using 1
    exact hg_at.differentiableWithinAt
  have hgzero : ∀ x ∈ Set.Ioi 0, deriv g x = 0 := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have hf_has : HasDerivAt f (1 / (2 * x)) x := by
      have h := (hf.differentiableAt (isOpen_ne.mem_nhds hxne)).hasDerivAt
      rwa [deriv_f_eq hf hPDE hxne] at h
    have hlog_has : HasDerivAt (fun y : ℝ => (1 / 2) * Real.log y)
        ((1 / 2) * (1 / x)) x := by
      have h := (Real.hasDerivAt_log hxne).const_mul (1 / 2)
      simpa [one_div] using h
    have hg_has : HasDerivAt g (1 / (2 * x) - (1 / 2) * (1 / x)) x :=
      hf_has.sub hlog_has
    rw [hg_has.deriv]
    field_simp [hxne]
    ring
  have hconst : g u = g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hgdiff hgzero hu
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
  have hg1 : g 1 = 0 := by
    simp [g, hf1]
  have hgu : g u = 0 := by rw [hconst, hg1]
  change f u - (1 / 2) * Real.log u = 0 at hgu
  linarith

private lemma f_neg_form {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f {u : ℝ | u ≠ 0})
    (hPDE : ∀ x y : ℝ, y ≠ 0 →
      deriv (fun s : ℝ => f (Real.exp s * y)) x +
        y * deriv (fun t : ℝ => f (Real.exp x * t)) y = 1) :
    ∃ D : ℝ, ∀ u : ℝ, u < 0 → f u = (1 / 2) * Real.log (-u) + D := by
  let g : ℝ → ℝ := fun x => f x - (1 / 2) * Real.log (-x)
  have hderiv_neglog : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun y : ℝ => (1 / 2) * Real.log (-y))
        ((1 / 2) * ((-x)⁻¹ * (-1))) x := by
    intro x hx
    have hnegx : -x ≠ 0 := neg_ne_zero.mpr hx
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := hasDerivAt_neg' x
    have h2 : HasDerivAt (fun y : ℝ => Real.log (-y)) ((-x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hnegx).comp x h1
    exact h2.const_mul (1 / 2)
  have hgdiff : DifferentiableOn ℝ g (Set.Iio 0) := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_lt hx
    have hf_at : DifferentiableAt ℝ f x := hf.differentiableAt (isOpen_ne.mem_nhds hxne)
    have hg_at : DifferentiableAt ℝ g x := by
      have h := hf_at.sub (hderiv_neglog x hxne).differentiableAt
      convert h using 1
    exact hg_at.differentiableWithinAt
  have hgzero : ∀ x ∈ Set.Iio 0, deriv g x = 0 := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_lt hx
    have hf_has : HasDerivAt f (1 / (2 * x)) x := by
      have h := (hf.differentiableAt (isOpen_ne.mem_nhds hxne)).hasDerivAt
      rwa [deriv_f_eq hf hPDE hxne] at h
    have hneglog_has := hderiv_neglog x hxne
    have hg_has : HasDerivAt g
        (1 / (2 * x) - (1 / 2) * ((-x)⁻¹ * (-1))) x :=
      hf_has.sub hneglog_has
    rw [hg_has.deriv]
    field_simp [hxne]
    ring
  refine ⟨g (-1), fun u hu => ?_⟩
  have hconst : g u = g (-1) :=
    isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio hgdiff hgzero hu
      (show (-1 : ℝ) ∈ Set.Iio 0 by norm_num)
  have hgu : f u - (1 / 2) * Real.log (-u) = g (-1) := hconst
  linarith

theorem p9 : p9_stmt := by
  intro f hf hPDE hf1
  exact ⟨f_pos_form hf hPDE hf1, f_neg_form hf hPDE⟩

end

end awesome_exams.ma127.midterm.y2019_spring.p9
