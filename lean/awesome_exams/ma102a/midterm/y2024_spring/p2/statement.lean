module

public import awesome_exams.ma102a.midterm.y2024_spring.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p2

@[expose] public section

open scoped Topology

/-!
# MA102a 2024 春 期中 第二大题命题

参考结论：当 $\alpha > 1$ 时极限存在且等于 $0$；
当 $\alpha \le 1$ 时极限不存在。
极限沿去心邻域 `𝓝[≠] (0 : ℝ × ℝ)` 定义；
不存在性写成不存在任何实极限值 `L`。
-/

/-- 当 $\alpha > 1$ 时，函数 `limExpr α` 在原点的去心极限存在且为 $0$。 -/
abbrev p2_exists_stmt : Prop :=
  ∀ α : ℝ, 1 < α →
    Filter.Tendsto (limExpr α) (𝓝[≠] (0 : ℝ × ℝ)) (𝓝 (0 : ℝ))

/-- 当 $\alpha \le 1$ 时，函数 `limExpr α` 在原点的去心极限不存在。 -/
abbrev p2_not_exists_stmt : Prop :=
  ∀ α : ℝ, α ≤ 1 →
    ¬ ∃ L : ℝ, Filter.Tendsto (limExpr α) (𝓝[≠] (0 : ℝ × ℝ)) (𝓝 L)

/-- 第二大题完整命题：
$\alpha > 1$ 时极限为 $0$，$\alpha \le 1$ 时极限不存在。 -/
abbrev p2_stmt : Prop :=
  p2_exists_stmt ∧ p2_not_exists_stmt

end

end awesome_exams.ma102a.midterm.y2024_spring.p2
