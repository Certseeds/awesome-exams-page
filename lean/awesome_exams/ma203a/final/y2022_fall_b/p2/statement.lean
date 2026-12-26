module

public import awesome_exams.ma203a.final.y2022_fall_b.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p2

@[expose] public section

/-- 第二大题命题：显式函数 `potential` 的梯度逐点等于题给向量场 `vecG`。
注：命题中的 `gradF` 基于 `deriv` 定义，未在命题表达式中显式合取 `Differentiable`；
本命题由 `p2` 定理证明，其证明过程已验证 `potential` 处处可微且导数等于给定场。 -/
abbrev p2_stmt : Prop :=
  ∀ p : Fin 3 → ℝ, gradF potential p = vecG p

end

end awesome_exams.ma203a.final.y2022_fall_b.p2
