module

public import awesome_exams.ma101a.final.y2024_fall.p3.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2024_fall.p3

open scoped Topology

public section

/-- 第 3 题：设 $f$ 在 $[-1,1]$ 上三阶连续可微且 $f'''(x)\ge0$ 对 $x\in[-1,1]$ 成立，
则 $f(1)\ge f(-1)+2f'(0)$。

证明：令 $I=[-1,1]$ 与 $g(x)=f(x)-f(-x)$。在 $I$ 上 $g$ 三阶连续可微；对内点
$x\in(-1,1)$，区间内各阶导数与通常导数一致，故 $g''(0)=0$、$g'(0)=2f'(0)$，
且对 $x\in(0,1)$ 有 $g'''(x)=f'''(x)+f'''(-x)\ge0$。在 $[0,1]$ 上依次对
$g''$、$g'$ 与 $h(x)=g(x)-2f'(0)x$ 应用 `monotoneOn_of_deriv_nonneg` 即得结论。 -/
theorem p3 : p3_stmt := by
  intro f hf hnonneg
  set I : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hI_uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)
  have hneg_maps : Set.MapsTo (fun x : ℝ => -x) I I := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hfneg : ContDiffOn ℝ 3 (fun x : ℝ => f (-x)) I :=
    hf.comp (contDiff_neg (𝕜 := ℝ) (n := 3)).contDiffOn hneg_maps
  let g : ℝ → ℝ := fun x => f x - f (-x)
  have hg : ContDiffOn ℝ 3 g I := hf.sub hfneg
  have hsub01 : Set.Icc (0 : ℝ) 1 ⊆ I := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hI_mem_nhds : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, I ∈ 𝓝 x := fun x hx =>
    Icc_mem_nhds hx.1 hx.2
  have hf_at : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ContDiffAt ℝ 3 f x := fun x hx =>
    hf.contDiffAt (hI_mem_nhds x hx)
  have hfneg_at : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ContDiffAt ℝ 3 (fun y : ℝ => f (-y)) x :=
    fun x hx => hfneg.contDiffAt (hI_mem_nhds x hx)
  have hg_at : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ContDiffAt ℝ 3 g x := fun x hx =>
    hg.contDiffAt (hI_mem_nhds x hx)
  have hiter_eq_at : ∀ (k : ℕ) (φ : ℝ → ℝ), ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      iteratedDerivWithin k φ I x = iteratedDeriv k φ x := by
    intro k
    induction k with
    | zero =>
      intro φ x _
      simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
    | succ k ih =>
      intro φ x hx
      rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
      have heq : iteratedDerivWithin k φ I =ᶠ[𝓝 x] iteratedDeriv k φ := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact ih φ y hy
      rw [derivWithin_of_mem_nhds (hI_mem_nhds x hx), heq.deriv_eq]
  have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg3 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      iteratedDeriv 3 g x = iteratedDeriv 3 f x + iteratedDeriv 3 f (-x) := by
    intro x hx
    change iteratedDeriv 3 (f - fun y : ℝ => f (-y)) x = _
    rw [iteratedDeriv_sub (hf_at x hx) (hfneg_at x hx),
      iteratedDeriv_comp_neg 3 f x]
    norm_num
  have hg2_zero : iteratedDerivWithin 2 g I 0 = 0 := by
    rw [hiter_eq_at 2 g 0 h0_ioo]
    change iteratedDeriv 2 (f - fun y : ℝ => f (-y)) 0 = 0
    rw [iteratedDeriv_sub ((hf_at 0 h0_ioo).of_le (by norm_num))
      ((hfneg_at 0 h0_ioo).of_le (by norm_num)),
      iteratedDeriv_comp_neg 2 f 0]
    norm_num
  have hg1_zero : iteratedDerivWithin 1 g I 0 = 2 * deriv f 0 := by
    rw [hiter_eq_at 1 g 0 h0_ioo]
    change iteratedDeriv 1 (f - fun y : ℝ => f (-y)) 0 = 2 * deriv f 0
    rw [iteratedDeriv_sub ((hf_at 0 h0_ioo).of_le (by norm_num))
      ((hfneg_at 0 h0_ioo).of_le (by norm_num)),
      iteratedDeriv_comp_neg 1 f 0, iteratedDeriv_one]
    norm_num
    ring
  have hmono2 : MonotoneOn (iteratedDerivWithin 2 g I) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
    · exact (hg.continuousOn_iteratedDerivWithin (by norm_num) hI_uniq).mono hsub01
    · exact (hg.differentiableOn_iteratedDerivWithin (by norm_num) hI_uniq).mono
        (interior_subset.trans hsub01)
    · intro x hx
      rw [interior_Icc] at hx
      have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hnx_ioo : -x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have heq : iteratedDerivWithin 2 g I =ᶠ[𝓝 x] iteratedDeriv 2 g := by
        filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
        exact hiter_eq_at 2 g y hy
      rw [heq.deriv_eq, ← iteratedDeriv_succ, hg3 x hx_ioo,
        ← hiter_eq_at 3 f x hx_ioo, ← hiter_eq_at 3 f (-x) hnx_ioo]
      have hxI : x ∈ I := ⟨hx_ioo.1.le, hx_ioo.2.le⟩
      have hnxI : -x ∈ I := ⟨hnx_ioo.1.le, hnx_ioo.2.le⟩
      linarith [hnonneg x hxI, hnonneg (-x) hnxI]
  have h2_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ iteratedDerivWithin 2 g I x := by
    intro x hx
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hle := hmono2 h0mem hx hx.1
    rwa [hg2_zero] at hle
  have hmono1 : MonotoneOn (iteratedDerivWithin 1 g I) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
    · exact (hg.continuousOn_iteratedDerivWithin (by norm_num) hI_uniq).mono hsub01
    · exact (hg.differentiableOn_iteratedDerivWithin (by norm_num) hI_uniq).mono
        (interior_subset.trans hsub01)
    · intro x hx
      rw [interior_Icc] at hx
      have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have heq : iteratedDerivWithin 1 g I =ᶠ[𝓝 x] iteratedDeriv 1 g := by
        filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
        exact hiter_eq_at 1 g y hy
      rw [heq.deriv_eq, ← iteratedDeriv_succ, ← hiter_eq_at 2 g x hx_ioo]
      exact h2_nonneg x ⟨hx.1.le, hx.2.le⟩
  let h : ℝ → ℝ := fun x => g x - (2 * deriv f 0) * x
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    have hgc : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hg.continuousOn.mono hsub01
    have hlin : ContinuousOn (fun x : ℝ => (2 * deriv f 0) * x) (Set.Icc (0 : ℝ) 1) :=
      (continuous_const.mul continuous_id).continuousOn
    exact hgc.sub hlin
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc (0 : ℝ) 1)) := by
    intro x hx
    rw [interior_Icc] at hx
    have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hgd : DifferentiableAt ℝ g x :=
      (hg_at x hx_ioo).differentiableAt (by norm_num)
    have hlin : DifferentiableAt ℝ (fun y : ℝ => (2 * deriv f 0) * y) x := by fun_prop
    exact (hgd.sub hlin).differentiableWithinAt
  have hmonoh : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hh_cont hh_diff ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hgd : DifferentiableAt ℝ g x :=
      (hg_at x hx_ioo).differentiableAt (by norm_num)
    have hlin : HasDerivAt (fun y : ℝ => (2 * deriv f 0) * y) (2 * deriv f 0) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * deriv f 0)
    have hsub : HasDerivAt h (deriv g x - 2 * deriv f 0) x := hgd.hasDerivAt.sub hlin
    rw [hsub.deriv, ← iteratedDeriv_one, ← hiter_eq_at 1 g x hx_ioo]
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hle := hmono1 h0mem hxmem hx.1.le
    rw [hg1_zero] at hle
    linarith
  have h0 : h 0 = 0 := by simp [h, g]
  have h1_eq : h 1 = f 1 - f (-1) - 2 * deriv f 0 := by simp [h, g]
  have h01 : h 0 ≤ h 1 :=
    hmonoh (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, by norm_num⟩)
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩) (by norm_num)
  rw [h0, h1_eq] at h01
  linarith

end

end awesome_exams.ma101a.final.y2024_fall.p3
