module

public import awesome_exams.ma203a.final.y2022_fall_b.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p3

@[expose] public section

/-- 第三题命题：级数 $\displaystyle\sum_{n=1}^{\infty} \frac{\ln(n+2022)\cos n}{n}$ 收敛。
表示为：存在有限实数极限 $L$，使得部分和 $\sum_{n=0}^{N-1} a_{n+1} = \sum_{k=1}^{N} a_k$
当 $N \to +\infty$ 时趋向 `nhds L`。
注意该级数仅为条件收敛（非绝对收敛），而 Mathlib 的 `Summable` 默认是无条件可和
（在实数上由 `summable_norm_iff` 等价于绝对可和），故此处用部分和序列收敛来刻画普通收敛。 -/
abbrev p3_stmt : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term (n + 1)) Filter.atTop (nhds L)

end

end awesome_exams.ma203a.final.y2022_fall_b.p3
