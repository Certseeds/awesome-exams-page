module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_1.statement
import Mathlib.Analysis.Normed.Module.RCLike.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_1

open Filter
open scoped Topology

public section

/-- 第 1-1 题（判断题，结论为真）：若 $f$ 在 $0$ 处连续，且
$\lim_{x \to 0} f(x)/x$ 存在，则 $f(0) = 0$。 -/
theorem p1_1 : p1_1_stmt := by
  intro f hf ⟨L, hL⟩
  -- 在去心邻域上 $f(x) = x \cdot (f(x) / x)$。
  have hEq : (fun x : ℝ => x * (f x / x)) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_div_cancel₀ (f x) hx
  -- $x \to 0$（沿去心邻域），故 $x \cdot (f(x)/x) \to 0 \cdot L = 0$。
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ => x * (f x / x)) (𝓝[≠] 0) (𝓝 (0 * L)) :=
    hx.mul hL
  -- 由 `hEq` 得 $f(x) \to 0$（沿去心邻域）。
  have hf0 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    simpa using hprod.congr' hEq
  -- 连续性给出 $f(x) \to f(0)$（沿去心邻域）。
  have hf' : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  -- 极限唯一性。
  exact tendsto_nhds_unique hf' hf0

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_1
