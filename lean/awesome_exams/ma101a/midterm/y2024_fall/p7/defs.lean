module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p7

open scoped BigOperators

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 7 题（数列平均的极限）的给定对象

原题面（七、（本题满分 8 分））：

> 求极限
> $$
> \lim \limits_{n \to \infty} \frac{1}{n} \sum_{i=1}^n
> \frac{\ln (1 + \frac{1}{i})}{\sin \frac{1}{i}}
> $$

本文件定义题面中的被加项 `term` 与前 $n$ 项平均量 `avg`；命题本身见
`statement.lean`。

形式化约定与陷阱说明：

- 自然对数 $\ln$ 编码为 `Real.log`；正弦 $\sin$ 编码为 `Real.sin`，自变量
  按弧度制解释，与数学分析惯例一致。
- 被加项
  $$\frac{\ln(1+\frac{1}{i})}{\sin\frac{1}{i}}$$
  编码为 `term i = Real.log (1 + 1 / (i : ℝ)) / Real.sin (1 / (i : ℝ))`；
  其中 $i$ 是自然数指标，先显式转换为实数 `(i : ℝ)` 再取倒数。
- 前 $n$ 项平均量
  $$\frac{1}{n}\sum_{i=1}^{n} \frac{\ln(1+\frac{1}{i})}{\sin\frac{1}{i}}$$
  编码为 `avg n = (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) n, term i`：
  - 求和号用 `∑ i ∈ Finset.Icc (1 : ℕ) n, ...` 表示 $i = 1, \dots, n$；
    求和指标 `i` 在 `Finset.Icc (1 : ℕ) n` 的上下文中被推断为 `ℕ`；
  - 题面中因子 $\frac{1}{n}$ 写在求和号前面，这里按同样顺序编码为乘在
    求和之外（`(1 / (n : ℝ)) * ∑ ...`，与 `(∑ ...) / (n : ℝ)` 等价）。
- 关于 $n = 0$：`Finset.Icc (1 : ℕ) 0 = ∅`，空和为 `0`；同时 Lean 中
  `(0 : ℝ)` 的倒数为 `0`（`1 / 0 = 0`），故 `avg 0 = 0`。题面只考虑
  $n \to \infty$，`avg` 在 $n = 0$ 处的约定值不影响极限命题。
- 关于 $i = 0$：求和范围从 $i = 1$ 开始，因此 `term 0` 从不出现在和式中。
  作为全函数，`term 0` 在 Lean 的除零约定下取
  `Real.log (1 + 1 / 0) / Real.sin 0 = Real.log 1 / 0 = 0 / 0 = 0`，
  但这只是全函数定义的附带值，无数学含义。
- 对 $i \ge 1$，有 $0 < \frac{1}{i} \le 1 < \frac{\pi}{2}$，故
  $1 + \frac{1}{i} > 1$（对数为正的真对数，无负数取对数问题），
  且 $\sin\frac{1}{i} \ne 0$，被加项都是通常意义下的良定义正实数，
  不存在真正的除零问题。
- 本文件设置 `autoImplicit = false`（见 `lakefile.toml`），所有变量均显式
  标注类型；`noncomputable` 因为 `Real.log`、`Real.sin` 与实数除法不作
  可计算解释。定义本身有完整的一阶逻辑含义，可直接用于极限陈述。
-/

/-- 题面中的被加项
$$\frac{\ln(1+\frac{1}{i})}{\sin\frac{1}{i}},\qquad i \ge 1.$$

编码为 `Real.log (1 + 1 / (i : ℝ)) / Real.sin (1 / (i : ℝ))`。
对 $i \ge 1$，$1 + 1/i > 1$ 且 $0 < 1/i \le 1 < \pi/2$，两项均良定义；
`i = 0` 的取值仅为 Lean 全函数除零约定的附带值，且 `term 0` 不在任何
题面出现的和式中（求和指标从 `1` 开始）。 -/
noncomputable def term (i : ℕ) : ℝ :=
  Real.log (1 + 1 / (i : ℝ)) / Real.sin (1 / (i : ℝ))

/-- 题面中的前 $n$ 项平均量
$$\frac{1}{n}\sum_{i=1}^{n}\frac{\ln(1+\frac{1}{i})}{\sin\frac{1}{i}}.$$

编码为 `(1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) n, term i`；
$n = 0$ 时为空和 `0` 且 `1 / (0 : ℝ) = 0`，故 `avg 0 = 0`，
不影响 $n \to \infty$ 的极限。 -/
noncomputable def avg (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) n, term i

end

end awesome_exams.ma101a.midterm.y2024_fall.p7
