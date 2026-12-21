module

public import awesome_exams.ma127.final.y2022_spring.p2_5.statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p2_5

open MeasureTheory Filter Set
open scoped Topology

public section

private noncomputable def phi25 (p : P3) : ℝ :=
  p 1 * Real.exp (p 0 * p 2)

private lemma vecF25_zero (p : P3) : vecF25 p 0 = p 1 * p 2 * Real.exp (p 0 * p 2) := by
  simp [vecF25]

private lemma vecF25_one (p : P3) : vecF25 p 1 = Real.exp (p 0 * p 2) := by
  simp [vecF25]

private lemma vecF25_two (p : P3) : vecF25 p 2 = p 0 * p 1 * Real.exp (p 0 * p 2) := by
  simp [vecF25]

private lemma coord_contDiff (γ : ℝ → P3) (hγ : ContDiff ℝ 1 γ) (i : Fin 3) :
    ContDiff ℝ 1 (fun t : ℝ => γ t i) := by
  have h := (contDiff_apply (𝕜 := ℝ) (n := (1 : WithTop ℕ∞))
    (F' := fun _ : Fin 3 => ℝ) i).comp hγ
  simpa [Function.comp_def] using h

private lemma coord_hasDerivAt (γ : ℝ → P3) (hγ : ContDiff ℝ 1 γ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => γ s i) (deriv (fun s : ℝ => γ s i) t) t := by
  have hd : Differentiable ℝ (fun s : ℝ => γ s i) :=
    (coord_contDiff γ hγ i).differentiable one_ne_zero
  exact (hd t).hasDerivAt

private lemma coord_deriv_continuous (γ : ℝ → P3) (hγ : ContDiff ℝ 1 γ) (i : Fin 3) :
    Continuous fun t : ℝ => deriv (fun s : ℝ => γ s i) t :=
  (coord_contDiff γ hγ i).continuous_deriv le_rfl

private lemma phi_hasDerivAt (γ : ℝ → P3) (hγ : ContDiff ℝ 1 γ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phi25 (γ s))
      (dot3 (vecF25 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)) t := by
  let x : ℝ → ℝ := fun s => γ s 0
  let y : ℝ → ℝ := fun s => γ s 1
  let z : ℝ → ℝ := fun s => γ s 2
  have hx : HasDerivAt x (deriv x t) t := by
    dsimp [x]
    exact coord_hasDerivAt γ hγ 0 t
  have hy : HasDerivAt y (deriv y t) t := by
    dsimp [y]
    exact coord_hasDerivAt γ hγ 1 t
  have hz : HasDerivAt z (deriv z t) t := by
    dsimp [z]
    exact coord_hasDerivAt γ hγ 2 t
  have hxz : HasDerivAt (fun s : ℝ => x s * z s)
      (deriv x t * z t + x t * deriv z t) t := hx.mul hz
  have hexp0 := (Real.hasDerivAt_exp (x t * z t)).comp t hxz
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (x s * z s))
      (Real.exp (x t * z t) * (deriv x t * z t + x t * deriv z t)) t := by
    simpa [Function.comp_def] using hexp0
  have hmul := hy.mul hexp
  have hfun : (fun s : ℝ => phi25 (γ s)) =
      fun s : ℝ => y s * Real.exp (x s * z s) := by
    funext s
    simp [phi25, x, y, z]
  rw [hfun]
  convert hmul using 1
  simp only [dot3, Fin.sum_univ_three, vecF25_zero, vecF25_one, vecF25_two, x, y, z]
  ring_nf

private lemma line_integrand_continuous (γ : ℝ → P3) (hγ : ContDiff ℝ 1 γ) :
    Continuous fun t : ℝ =>
      dot3 (vecF25 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t) := by
  have hc : ∀ i : Fin 3, Continuous fun t : ℝ => γ t i :=
    fun i => (coord_contDiff γ hγ i).continuous
  have hd : ∀ i : Fin 3, Continuous fun t : ℝ => deriv (fun s : ℝ => γ s i) t :=
    fun i => coord_deriv_continuous γ hγ i
  have hF0 : Continuous fun t : ℝ => γ t 1 * γ t 2 * Real.exp (γ t 0 * γ t 2) :=
    ((hc 1).mul (hc 2)).mul (Real.continuous_exp.comp ((hc 0).mul (hc 2)))
  have hF1 : Continuous fun t : ℝ => Real.exp (γ t 0 * γ t 2) :=
    Real.continuous_exp.comp ((hc 0).mul (hc 2))
  have hF2 : Continuous fun t : ℝ => γ t 0 * γ t 1 * Real.exp (γ t 0 * γ t 2) :=
    ((hc 0).mul (hc 1)).mul (Real.continuous_exp.comp ((hc 0).mul (hc 2)))
  have hsum : Continuous fun t : ℝ =>
      (γ t 1 * γ t 2 * Real.exp (γ t 0 * γ t 2)) * deriv (fun s : ℝ => γ s 0) t +
        (Real.exp (γ t 0 * γ t 2)) * deriv (fun s : ℝ => γ s 1) t +
        (γ t 0 * γ t 1 * Real.exp (γ t 0 * γ t 2)) *
          deriv (fun s : ℝ => γ s 2) t :=
    ((hF0.mul (hd 0)).add (hF1.mul (hd 1))).add (hF2.mul (hd 2))
  convert hsum using 1
  funext t
  simp only [dot3, Fin.sum_univ_three, vecF25_zero, vecF25_one, vecF25_two]

theorem p2_5 : p2_5_stmt := by
  intro γ a b hab hγ hstart hend
  unfold lineIntegral25
  have hcont := line_integrand_continuous γ hγ
  have hint : IntervalIntegrable
      (fun t : ℝ => dot3 (vecF25 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t))
      volume a b := hcont.intervalIntegrable a b
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => phi25 (γ s))
        (dot3 (vecF25 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)) t :=
    fun t _ => phi_hasDerivAt γ hγ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [hend, hstart]
  simp [phi25, end25, start25]
  norm_num

end

end awesome_exams.ma127.final.y2022_spring.p2_5
