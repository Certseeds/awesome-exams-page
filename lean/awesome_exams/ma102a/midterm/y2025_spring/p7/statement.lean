module

public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p7

@[expose] public section

/-!
# MA102a 2025 春 期中 第七大题：命题陈述

设 $E$ 是 $\mathbb{R}^{n}$ 中的稠密集（即对任意 $a \in \mathbb{R}^{n}$ 及任意 $r > 0$，
均有 $B_{r}(a) \cap E \neq \varnothing$），证明 $E' = \mathbb{R}^{n}$。

注意 $E'$ 为导集（全体聚点/极限点的集合），对应 Mathlib 的 `derivedSet E`
（定义为 `{x | AccPt x (𝓟 E)}`，即以去心邻域滤子 `𝓝[≠] x` 聚于 `E`），
不要写成闭包 `closure E`。稠密前提直接按题面给定的开球交非空形式写出。
由 `accPt_iff_nhds`（或 `accPt_principal_iff` 配合邻域球取异于 `x` 的点）
配合稠密球交非空前提即可证明；空间取 `Fin n → ℝ`，前提 `0 < n` 保证空间至少一维
（`n = 0` 时 `Fin 0 → ℝ` 为单点离散空间，去心邻域为空，导集恒为空集，故须排除）。
-/

/-- 第七大题命题：正维数空间中稠密集的导集为全空间，即 `derivedSet E = Set.univ`。 -/
abbrev p7_stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (E : Set (Fin n → ℝ)),
    (∀ a : Fin n → ℝ, ∀ r : ℝ, 0 < r → (Metric.ball a r ∩ E).Nonempty) →
    derivedSet E = Set.univ

end

end awesome_exams.ma102a.midterm.y2025_spring.p7
