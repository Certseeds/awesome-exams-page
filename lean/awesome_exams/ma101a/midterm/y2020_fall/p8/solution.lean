module

public import awesome_exams.ma101a.midterm.y2020_fall.p8.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.RCLike.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p8

public section

/-! ### 证明

记
$$c = \frac{f(x_0)}{(x_0 - a)(x_0 - b)},\qquad
  P(t) = c (t - a)(t - b),$$
则 $P$ 是过 $(a, 0)$、$(b, 0)$、$(x_0, f(x_0))$ 的二次插值多项式，
且 $P''(t) = 2c = \dfrac{2 f(x_0)}{(x_0 - a)(x_0 - b)}$ 为常数。

令 $g = f - P$，则 $g(a) = g(x_0) = g(b) = 0$。对 $g$ 在 $[a, x_0]$ 上用 Rolle 定理得
$c_1 \in (a, x_0)$ 使 $g'(c_1) = 0$；在 $[x_0, b]$ 上用 Rolle 定理得 $c_2 \in (x_0, b)$ 使
$g'(c_2) = 0$。因为 $g$ 在 $(a,b)$ 上二阶可导，所以 $g'$ 在 $(a,b)$ 上可导从而连续，
故 $g'$ 在 $[c_1, c_2]$ 上连续。再对 $g'$ 在 $[c_1, c_2]$ 上用 Rolle 定理，得
$\xi \in (c_1, c_2) \subset (a,b)$ 使 $g''(\xi) = 0$，即
$f''(\xi) = P''(\xi) = 2c$。 -/

/-- 第 8 题（二阶中值定理）：若 $f$ 在 $[a,b]$ 上连续、在 $(a,b)$ 上二阶可导且
$f(a)=f(b)=0$，则对任意 $x_0 \in (a,b)$，存在 $\xi \in (a,b)$ 使
$f''(\xi) = \dfrac{2f(x_0)}{(x_0-a)(x_0-b)}$。 -/
theorem p8 : p8_stmt := by
  intro a b hab f hf_cont hf_diff hf_diff2 hfa hfb x0 hx0
  -- $x_0 \in (a,b)$，故 $a < x_0 < b$，分母 $(x_0-a)(x_0-b) \ne 0$。
  have hx0a : a < x0 := hx0.1
  have hx0b : x0 < b := hx0.2
  have hden : (x0 - a) * (x0 - b) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  -- 插值系数与插值多项式。
  let c : ℝ := f x0 / ((x0 - a) * (x0 - b))
  let P : ℝ → ℝ := fun t => c * ((t - a) * (t - b))
  -- $P$ 的导数：$P'(t) = c((t-b)+(t-a))$。
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (c * ((t - b) + (t - a))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h2 : HasDerivAt (fun s : ℝ => s - b) 1 t := (hasDerivAt_id t).sub_const b
    have h3 : HasDerivAt (fun s : ℝ => (s - a) * (s - b)) (1 * (t - b) + (t - a) * 1) t :=
      h1.mul h2
    simpa [P, one_mul, mul_one] using h3.const_mul c
  -- $P'$ 作为函数等于 $\lambda t.\, c((t-b)+(t-a))$。
  have hderivP : deriv P = fun t : ℝ => c * ((t - b) + (t - a)) := by
    funext t
    exact (hP_deriv t).deriv
  -- $P''(t) = 2c$。
  have hQ_deriv :
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * ((s - b) + (s - a))) (2 * c) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s - b) 1 t := (hasDerivAt_id t).sub_const b
    have h2 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h3 : HasDerivAt (fun s : ℝ => (s - b) + (s - a)) (1 + 1) t := h1.add h2
    have hc2 : c * (1 + 1) = 2 * c := by ring
    simpa [hc2] using h3.const_mul c
  have hderiv2P : ∀ t : ℝ, deriv (deriv P) t = 2 * c := by
    intro t
    rw [hderivP]
    exact (hQ_deriv t).deriv
  -- $P$ 连续，$P(a)=P(b)=0$，$P(x_0)=f(x_0)$。
  have hP_cont : Continuous P :=
    continuous_iff_continuousAt.mpr fun t => (hP_deriv t).continuousAt
  have hP_a : P a = 0 := by
    change c * ((a - a) * (a - b)) = 0
    ring
  have hP_b : P b = 0 := by
    change c * ((b - a) * (b - b)) = 0
    ring
  have hP_x0 : P x0 = f x0 := by
    change c * ((x0 - a) * (x0 - b)) = f x0
    rw [show c = f x0 / ((x0 - a) * (x0 - b)) from rfl, div_mul_cancel₀ _ hden]
  -- 辅助函数 $g = f - P$。
  let g : ℝ → ℝ := f - P
  have hg_a : g a = 0 := by
    change f a - P a = 0
    rw [hfa, hP_a]
    ring
  have hg_b : g b = 0 := by
    change f b - P b = 0
    rw [hfb, hP_b]
    ring
  have hg_x0 : g x0 = 0 := by
    change f x0 - P x0 = 0
    rw [hP_x0]
    ring
  -- $g$ 在 $[a,x_0]$ 与 $[x_0,b]$ 上连续。
  have hg_cont_a_x0 : ContinuousOn g (Set.Icc a x0) :=
    (hf_cont.mono (Set.Icc_subset_Icc le_rfl hx0.2.le)).sub hP_cont.continuousOn
  have hg_cont_x0_b : ContinuousOn g (Set.Icc x0 b) :=
    (hf_cont.mono (Set.Icc_subset_Icc hx0.1.le le_rfl)).sub hP_cont.continuousOn
  -- 对 $g$ 分别在 $[a,x_0]$、$[x_0,b]$ 上用 Rolle 定理。
  obtain ⟨c1, hc1_mem, hc1_zero⟩ :=
    exists_deriv_eq_zero (f := g) hx0.1 hg_cont_a_x0 (hg_a.trans hg_x0.symm)
  obtain ⟨c2, hc2_mem, hc2_zero⟩ :=
    exists_deriv_eq_zero (f := g) hx0.2 hg_cont_x0_b (hg_x0.trans hg_b.symm)
  -- $g$ 在 $(a,b)$ 上可导，且 $g'(x) = f'(x) - c((x-b)+(x-a))$。
  have hderiv_g_eq : ∀ x ∈ Set.Ioo a b,
      deriv g x = deriv f x - c * ((x - b) + (x - a)) := by
    intro x hx
    have hfx : HasDerivAt f (deriv f x) x :=
      (hf_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    have hsub : HasDerivAt (f - P) (deriv f x - c * ((x - b) + (x - a))) x :=
      hfx.sub (hP_deriv x)
    exact hsub.deriv
  -- $g'$ 在 $(a,b)$ 上可导，且 $g''(x) = f''(x) - 2c$。
  have hg_deriv2 : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (deriv g) (deriv (deriv f) x - 2 * c) x := by
    intro x hx
    have hfx2 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      (hf_diff2.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    have hsub : HasDerivAt (fun y : ℝ => deriv f y - c * ((y - b) + (y - a)))
        (deriv (deriv f) x - 2 * c) x := hfx2.sub (hQ_deriv x)
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hderiv_g_eq y hy
  -- 故 $g'$ 在 $(a,b)$ 上连续，从而在 $[c_1,c_2]$ 上连续。
  have hcont_deriv_g : ContinuousOn (deriv g) (Set.Icc c1 c2) := by
    have hdiff : DifferentiableOn ℝ (deriv g) (Set.Ioo a b) :=
      fun x hx => (hg_deriv2 x hx).differentiableAt.differentiableWithinAt
    exact hdiff.continuousOn.mono (Set.Icc_subset_Ioo hc1_mem.1 hc2_mem.2)
  have hc1_lt_c2 : c1 < c2 := by
    have h1 : c1 < x0 := hc1_mem.2
    have h2 : x0 < c2 := hc2_mem.1
    linarith
  -- 对 $g'$ 在 $[c_1,c_2]$ 上用 Rolle 定理。
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
    exists_deriv_eq_zero (f := deriv g) hc1_lt_c2 hcont_deriv_g
      (hc1_zero.trans hc2_zero.symm)
  have hξ_in : ξ ∈ Set.Ioo a b :=
    ⟨hc1_mem.1.trans hξ_mem.1, hξ_mem.2.trans hc2_mem.2⟩
  -- $g''(\xi)=0$ 给出 $f''(\xi)=P''(\xi)=2c$。
  refine ⟨ξ, hξ_in, ?_⟩
  have hval : deriv (deriv f) ξ = 2 * c := by
    have hg2 : HasDerivAt (deriv g) (deriv (deriv f) ξ - 2 * c) ξ :=
      hg_deriv2 ξ hξ_in
    have hderiv_eq : deriv (deriv g) ξ = deriv (deriv f) ξ - 2 * c := hg2.deriv
    have h0 : deriv (deriv f) ξ - 2 * c = 0 := by
      rw [← hderiv_eq]
      exact hξ_zero
    exact sub_eq_zero.mp h0
  rw [hval]
  change 2 * (f x0 / ((x0 - a) * (x0 - b))) = 2 * f x0 / ((x0 - a) * (x0 - b))
  ring

end

end awesome_exams.ma101a.midterm.y2020_fall.p8
