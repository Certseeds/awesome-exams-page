module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p1_2

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 1-2 题（判断题）

原题面：在 $[a,b]$ 上的连续函数必有原函数。

该命题为**真**：若 $f$ 在 $[a,b]$ 上连续，令
$F(x)=\int_a^x f(t)\,dt$，则 $F$ 在 $[a,b]$ 上连续，且在每个 $x\in[a,b]$
处（在闭区间上的单侧/双侧意义下）有导数 $F'(x)=f(x)$。因此 $F$ 是 $f$ 在
$[a,b]$ 上的一个原函数。

形式化约定：
- 闭区间取 `Set.Icc a b`，并显式假设 `a < b`（保证区间非退化；若 `a ≥ b`
  命题在空区间上平凡成立，但原题默认 $[a,b]$ 为非退化闭区间）；
- “$F$ 在 $[a,b]$ 上连续” 写为 `ContinuousOn F (Set.Icc a b)`；
- “$F$ 是 $f$ 在 $[a,b]$ 上的原函数” 按闭区间上的导数理解，即在每个
  $x\in[a,b]$ 处，$F$ 在 $[a,b]$ 内的导数存在且等于 $f(x)$，写为
  `HasDerivWithinAt F (f x) (Set.Icc a b) x`。这同时覆盖了内点的通常导数
  以及端点的单侧导数。
-/

/-- 第 1-2 题（判断题，结论为真）：闭区间 $[a,b]$ 上的连续函数存在原函数
$F$，它连续于 $[a,b]$ 且在 $[a,b]$ 内每一点处（在区间内的意义下）导数为 $f$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc a b) →
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc a b) ∧
      ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (f x) (Set.Icc a b) x

end

end awesome_exams.ma101a.final.y2020_fall.p1_2
