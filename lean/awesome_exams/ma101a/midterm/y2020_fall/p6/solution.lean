module

public import awesome_exams.ma101a.midterm.y2020_fall.p6.statement

import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p6

open Filter
open scoped Topology

public section

/-! ### 证明

记 $S=(x_0,x_0+\delta)$。要证 $f$ 在 $x_0$ 处沿 `Ici x0` 的导数为 `L`，等价于
证明差商 `slope f x0 t = (f t - f x0) / (t - x0)` 沿 $t \to x_0^+$ 趋于 `L`
（`hasDerivWithinAt_iff_tendsto_slope'`，其中 `Ioi x0` 不含 `x0`；再用
`hasDerivWithinAt_Ioi_iff_Ici` 把 `Ioi` 换回 `Ici`）。

对任意 $t\in S$，在 $[x_0,t]$ 上对 `f` 用 Lagrange 中值定理
（`exists_deriv_eq_slope'`），得 $c(t)\in(x_0,t)$ 使
`deriv f (c t) = slope f x0 t`。给定 $\varepsilon>0$，`deriv f` 在 $x_0$ 的右极限为
`L` 且 `(x0, x0+δ)` 是右邻域，故存在 $u>x_0$ 使对一切 $\xi\in(x_0,u)$ 有
`dist (deriv f ξ) L < ε` 且 $\xi\in S$。于是当 $t\in(x_0,u)$ 时
$c(t)\in(x_0,t)\subseteq(x_0,u)$，从而 `dist (slope f x0 t) L = dist (deriv f (c t)) L < ε`。
即 `slope f x0 t → L`（沿 `𝓝[>] x0`），结论成立。 -/

/-- 第 6 题：若 `f` 在 `[x0, x0+δ]` 上连续、在 `(x0, x0+δ)` 上可导，且 `f'` 在 `x0`
处的右极限存在并等于 `L`（`Tendsto (deriv f) (𝓝[>] x0) (𝓝 L)`），则 `f` 在 `x0` 处有
右导数且其值等于该极限，即 `HasDerivWithinAt f L (Set.Ici x0) x0`。 -/
theorem p6 : p6_stmt := by
  intro x0 δ hδ f hcont hdiff L hlim
  -- 只需在 `Ioi x0` 上证明 `HasDerivWithinAt`，再用 `Ioi ↔ Ici` 换回
  rw [← hasDerivWithinAt_Ioi_iff_Ici]
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : x0 ∉ Set.Ioi x0)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- `deriv f` 在 `x0` 的右邻域内与 `L` 的误差小于 `ε`
  have hclose : ∀ᶠ ξ in 𝓝[>] x0, dist (deriv f ξ) L < ε :=
    (Metric.tendsto_nhds.mp hlim ε hε)
  -- `t` 落在 `(x0, x0+δ)` 内，使得可以在 `[x0, t]` 上应用 MVT
  have hS_mem : Set.Ioo x0 (x0 + δ) ∈ 𝓝[>] x0 :=
    Ioo_mem_nhdsGT (a := x0 + δ) (b := x0) (by linarith)
  have hboth : ∀ᶠ ξ in 𝓝[>] x0,
      ξ ∈ Set.Ioo x0 (x0 + δ) ∧ dist (deriv f ξ) L < ε := by
    filter_upwards [hS_mem, hclose] with ξ hξ hdist
    exact ⟨hξ, hdist⟩
  -- 从右邻域中取出一个区间 `(x0, u)`
  obtain ⟨u, hu, hsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (show x0 < x0 + δ by linarith)).mp hboth
  -- 在 `(x0, u)` 上 slope 与 `L` 的误差小于 `ε`
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hu) ?_
  intro t ht
  have htS : t ∈ Set.Ioo x0 (x0 + δ) := (hsub ht).1
  -- 在 `[x0, t]` 上应用 Lagrange 中值定理
  obtain ⟨c, hc, hcslope⟩ := exists_deriv_eq_slope' f ht.1
    (hcont.mono (Set.Icc_subset_Icc le_rfl htS.2.le))
    (hdiff.mono (Set.Ioo_subset_Ioo_right htS.2.le))
  have hc' : c ∈ Set.Ioo x0 u := ⟨hc.1, lt_trans hc.2 ht.2⟩
  have hdist : dist (deriv f c) L < ε := (hsub hc').2
  rwa [hcslope] at hdist

end

end awesome_exams.ma101a.midterm.y2020_fall.p6
