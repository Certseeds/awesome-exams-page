module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p3

@[expose] public section

/-!
# MA203a 2022 秋 期末 B 卷 第三大题的定义

题面：证明级数 $\displaystyle\sum_{n=1}^{\infty} \frac{\ln(n+2022)\cos n}{n}$ 收敛。

建模说明：
- 通项定义为 `term k = Real.log (k + 2022) * Real.cos k / k`，其中 `k : ℕ` 表示原级数中的下标 `n`，
  原级数从 `n = 1` 起求和（`term 0` 仅因 Lean 除零约定而为 0，不进入求和范围）。
- 该级数为**条件收敛而非绝对收敛**（绝对值级数与 $\ln n / n$ 同阶而发散），
  而在 Mathlib 中 `Summable f` 默认采用 `SummationFilter.unconditional`（无条件可和），
  对实数级数由 `summable_norm_iff` 可知其等价于绝对可和。
  因此收敛性在命题中用部分和序列的极限存在来刻画。
-/

/-- 第 `k` 项通项 $a_k = \dfrac{\ln(k+2022)\cos k}{k}$（对应原题下标 $n=k$，从 $1$ 起求和）。 -/
noncomputable def term (k : ℕ) : ℝ :=
  Real.log (k + 2022) * Real.cos k / k

end

end awesome_exams.ma203a.final.y2022_fall_b.p3
