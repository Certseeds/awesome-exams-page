module

public import awesome_exams.ma101a.final.y2024_fall.p5.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2024_fall.p5

open Filter
open scoped Topology

public section

/-- 第 5 题：若 $f$ 在 $(a,b)$ 上可导且 $\lim_{x\to b^-}f(x)=+\infty$，
则 $f'$ 在 $b$ 的每个左邻域 $(b-\delta,b)\cap(a,b)$ 中无上界。

证明（反证）：若存在 $M$ 与 $\delta>0$，使得对一切
$x\in(b-\delta,b)\cap(a,b)$ 有 $f'(x)\le M$，取
$x_0\in(\max(a,b-\delta),b)$。对任意 $y\in(x_0,b)$，在 $[x_0,y]$ 上用 Lagrange 中值定理，
存在 $c\in(x_0,y)$ 使
$f(y)-f(x_0)=f'(c)(y-x_0)\le M(y-x_0)\le |M|(b-x_0)$，
故 $f(y)\le C:=f(x_0)+|M|(b-x_0)$。但当 $y\to b^-$ 时 $f(y)\to+\infty$，
这与 $f(y)\le C$ 矛盾。 -/
theorem p5 : p5_stmt := by
  intro a b f hab hdiff hlim M δ hδ
  by_contra hnot
  have hle : ∀ x ∈ Set.Ioo (b - δ) b ∩ Set.Ioo a b, deriv f x ≤ M := by
    intro x hx
    have hlt : ¬ M < deriv f x := by
      intro hlt
      exact hnot ⟨x, hx, hlt⟩
    exact not_lt.mp hlt
  let c : ℝ := max a (b - δ)
  have hc_lt_b : c < b := max_lt hab (by linarith)
  let x0 : ℝ := (c + b) / 2
  have hc_lt_x0 : c < x0 := by dsimp [x0]; linarith
  have hx0_lt_b : x0 < b := by dsimp [x0]; linarith
  have hx0_a : a < x0 := lt_of_le_of_lt (le_max_left a (b - δ)) hc_lt_x0
  have hx0_bδ : b - δ < x0 := lt_of_le_of_lt (le_max_right a (b - δ)) hc_lt_x0
  let C : ℝ := f x0 + |M| * (b - x0)
  have hbound : ∀ y ∈ Set.Ioo x0 b, f y ≤ C := by
    intro y hy
    have hx0y : x0 < y := hy.1
    have hyb : y < b := hy.2
    have hsubIcc : Set.Icc x0 y ⊆ Set.Ioo a b := by
      intro z hz
      exact ⟨lt_of_lt_of_le hx0_a hz.1, lt_of_le_of_lt hz.2 hyb⟩
    have hfc : ContinuousOn f (Set.Icc x0 y) := by
      intro z hz
      exact (hdiff z (hsubIcc hz)).continuousAt.continuousWithinAt
    have hfd : DifferentiableOn ℝ f (Set.Ioo x0 y) := by
      intro z hz
      exact (hdiff z (hsubIcc (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
    obtain ⟨cc, hcc_mem, hcc_slope⟩ := exists_deriv_eq_slope f hx0y hfc hfd
    have hcc_x0b : cc ∈ Set.Ioo x0 b := ⟨hcc_mem.1, lt_trans hcc_mem.2 hyb⟩
    have hcc_S : cc ∈ Set.Ioo (b - δ) b ∩ Set.Ioo a b :=
      ⟨⟨lt_of_lt_of_le hx0_bδ hcc_x0b.1.le, hcc_x0b.2⟩,
        hsubIcc (Set.Ioo_subset_Icc_self hcc_mem)⟩
    have hderiv_le : deriv f cc ≤ M := hle cc hcc_S
    have hpos : 0 < y - x0 := sub_pos.mpr hx0y
    have hmul_eq : deriv f cc * (y - x0) = f y - f x0 := by
      rw [hcc_slope]
      field_simp [ne_of_gt hpos]
    have h1 : deriv f cc * (y - x0) ≤ M * (y - x0) :=
      mul_le_mul_of_nonneg_right hderiv_le hpos.le
    have h2 : M * (y - x0) ≤ |M| * (y - x0) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) hpos.le
    have h3 : |M| * (y - x0) ≤ |M| * (b - x0) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg M)
    have : f y ≤ C := by
      dsimp [C]
      linarith
    exact this
  have hbig : ∀ᶠ y in 𝓝[Set.Ioo a b] b, C + 1 ≤ f y :=
    Filter.tendsto_atTop.1 hlim (C + 1)
  have hnear : ∀ᶠ y in 𝓝[Set.Ioo a b] b, y ∈ Set.Ioo x0 b := by
    have hgt : ∀ᶠ y in 𝓝 b, x0 < y := Ioi_mem_nhds hx0_lt_b
    have hmem : ∀ᶠ y in 𝓝[Set.Ioo a b] b, y ∈ Set.Ioo a b := self_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds hgt, hmem] with y hygt hymem
    exact ⟨hygt, hymem.2⟩
  have hcontra : ∀ᶠ y in 𝓝[Set.Ioo a b] b, False := by
    filter_upwards [hbig, hnear] with y hbigy hney
    have hfy : f y ≤ C := hbound y hney
    linarith
  have hNeBot : (𝓝[Set.Ioo a b] b).NeBot := right_nhdsWithin_Ioo_neBot hab
  obtain ⟨y, hy⟩ := hcontra.exists
  exact hy

end

end awesome_exams.ma101a.final.y2024_fall.p5
