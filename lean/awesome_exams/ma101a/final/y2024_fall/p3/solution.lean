module

public import awesome_exams.ma101a.final.y2024_fall.p3.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2024_fall.p3

open scoped Topology

public section

/-- 第 3 题：设 $f$ 三阶连续可微且 $f'''(x)\ge0$ 对 $x\in[-1,1]$ 成立，
则 $f(1)\ge f(-1)+2f'(0)$。

证明：令 $g(x)=f(x)-f(-x)$。则 $g(0)=0$，$g''(0)=0$，$g'(0)=2f'(0)$，且对
$x\in[0,1]$ 有
$$g'''(x)=f'''(x)+f'''(-x)\ge0.$$
于是由 `monotoneOn_of_deriv_nonneg`，$g''$ 在 $[0,1]$ 上单调递增，从而
$g''\ge g''(0)=0$；再次应用同一引理得 $g'$ 在 $[0,1]$ 上单调递增，故
$g'(x)\ge g'(0)=2f'(0)$。令 $h(x)=g(x)-2f'(0)x$，则 $h'(x)=g'(x)-2f'(0)\ge0$，
因而 $h$ 在 $[0,1]$ 上单调递增，$h(1)\ge h(0)=0$，即
$f(1)-f(-1)-2f'(0)\ge0$。 -/
theorem p3 : p3_stmt := by
  intro f hf hnonneg
  let g : ℝ → ℝ := fun x => f x - f (-x)
  have hfneg : ContDiff ℝ 3 (fun x : ℝ => f (-x)) := by
    simpa [Function.comp_def] using hf.comp (contDiff_neg (𝕜 := ℝ) (n := 3))
  have hg : ContDiff ℝ 3 g := hf.sub hfneg
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hfneg2 : ContDiff ℝ 2 (fun x : ℝ => f (-x)) := hfneg.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfneg1 : ContDiff ℝ 1 (fun x : ℝ => f (-x)) := hfneg.of_le (by norm_num)
  have hg3 : ∀ x : ℝ,
      iteratedDeriv 3 g x = iteratedDeriv 3 f x + iteratedDeriv 3 f (-x) := by
    intro x
    change iteratedDeriv 3 (f - fun y : ℝ => f (-y)) x = _
    rw [iteratedDeriv_sub hf.contDiffAt hfneg.contDiffAt,
      iteratedDeriv_comp_neg 3 f x]
    norm_num
  have hg2_zero : iteratedDeriv 2 g 0 = 0 := by
    change iteratedDeriv 2 (f - fun y : ℝ => f (-y)) 0 = 0
    rw [iteratedDeriv_sub hf2.contDiffAt hfneg2.contDiffAt,
      iteratedDeriv_comp_neg 2 f 0]
    norm_num
  have hg1_zero : iteratedDeriv 1 g 0 = 2 * deriv f 0 := by
    change iteratedDeriv 1 (f - fun y : ℝ => f (-y)) 0 = 2 * deriv f 0
    rw [iteratedDeriv_sub hf1.contDiffAt hfneg1.contDiffAt,
      iteratedDeriv_comp_neg 1 f 0, iteratedDeriv_one]
    norm_num
    ring
  have hmono2 : MonotoneOn (iteratedDeriv 2 g) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
    · exact (hg.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
    · exact ((hg.differentiable_iteratedDeriv 2 (by norm_num)).differentiableOn)
    · intro x hx
      rw [interior_Icc] at hx
      have hxeq : deriv (iteratedDeriv 2 g) x = iteratedDeriv 3 g x := by
        rw [← iteratedDeriv_succ]
      rw [hxeq, hg3 x]
      have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx2 : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := hnonneg x hx1
      have h2 := hnonneg (-x) hx2
      linarith
  have h2_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ iteratedDeriv 2 g x := by
    intro x hx
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hle := hmono2 h0mem hx hx.1
    rwa [hg2_zero] at hle
  have hmono1 : MonotoneOn (iteratedDeriv 1 g) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
    · exact (hg.continuous_iteratedDeriv 1 (by norm_num)).continuousOn
    · exact ((hg.differentiable_iteratedDeriv 1 (by norm_num)).differentiableOn)
    · intro x hx
      rw [interior_Icc] at hx
      have hxeq : deriv (iteratedDeriv 1 g) x = iteratedDeriv 2 g x := by
        rw [← iteratedDeriv_succ]
      rw [hxeq]
      exact h2_nonneg x ⟨hx.1.le, hx.2.le⟩
  let h : ℝ → ℝ := fun x => g x - (2 * deriv f 0) * x
  have hg_diff : Differentiable ℝ g :=
    hg.differentiable (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous h := by
      have hgcont : Continuous g := hg.continuous
      have hlin : Continuous (fun x : ℝ => (2 * deriv f 0) * x) := by fun_prop
      exact hgcont.sub hlin
    exact hc.continuousOn
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc (0 : ℝ) 1)) := by
    have hd : Differentiable ℝ h := by
      have hlin : Differentiable ℝ (fun x : ℝ => (2 * deriv f 0) * x) := by fun_prop
      exact hg_diff.sub hlin
    exact hd.differentiableOn
  have hderiv_h : ∀ x : ℝ,
      deriv h x = iteratedDeriv 1 g x - 2 * deriv f 0 := by
    intro x
    have hgd : DifferentiableAt ℝ g x := hg_diff x
    have hlin : HasDerivAt (fun y : ℝ => (2 * deriv f 0) * y)
        (2 * deriv f 0) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * deriv f 0)
    have hsub : HasDerivAt h (deriv g x - 2 * deriv f 0) x := by
      have hgsub := hgd.hasDerivAt.sub hlin
      convert hgsub using 1
    rw [hsub.deriv, iteratedDeriv_one]
  have hmonoh : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hh_cont hh_diff ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hderiv_h x]
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hle := hmono1 h0mem hxmem hx.1.le
    rw [hg1_zero] at hle
    linarith
  have h0 : h 0 = 0 := by simp [h, g]
  have h1_eq : h 1 = f 1 - f (-1) - 2 * deriv f 0 := by
    simp [h, g]
  have h01 : h 0 ≤ h 1 :=
    hmonoh (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, by norm_num⟩)
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩) (by norm_num)
  rw [h0, h1_eq] at h01
  linarith

end

end awesome_exams.ma101a.final.y2024_fall.p3
