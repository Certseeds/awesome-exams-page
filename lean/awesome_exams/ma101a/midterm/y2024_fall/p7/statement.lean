module

public import awesome_exams.ma101a.midterm.y2024_fall.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p7

open Filter
open scoped Topology BigOperators

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 7 题（求数列平均的极限）

原题面（七、（本题满分 8 分））：

> 求极限
> $$
> \lim \limits_{n \to \infty} \frac{1}{n} \sum_{i=1}^n
> \frac{\ln (1 + \frac{1}{i})}{\sin \frac{1}{i}}
> $$

被加项与前 $n$ 项平均量已在 `defs.lean` 中定义为

- `term i = Real.log (1 + 1 / (i : ℝ)) / Real.sin (1 / (i : ℝ))`（$i \ge 1$），
- `avg n = (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) n, term i`。

本单元只陈述命题 `p7_stmt`，不写证明。

## 形式化约定

- 数列极限 $\lim_{n\to\infty}$ 编码为 `Filter.Tendsto ... atTop ...`：
  `atTop` 是 `ℕ` 上的「$n \to \infty$」滤子，`Tendsto (fun n : ℕ => avg n)
  atTop (𝓝 1)` 表示 `avg n` 最终任意接近 `1`。
- 「求极限」题须把明确结论写入命题：本题极限值为 **`1`**，
  故目标滤子为 `𝓝 1`（`1` 由 `avg n : ℝ` 推断为实数）。
  不能只写 `∃ L, Tendsto ...` 或单纯的存在性；必须固定数值 `1`。
- 题面平均量按 `defs.lean` 的 `avg` 编码：
  $$\frac{1}{n}\sum_{i=1}^{n}\text{term}(i)
  = \left(\frac{1}{n}\right)\cdot \sum_{i=1}^{n}\text{term}(i),$$
  即因子 `1 / (n : ℝ)` 写在求和号之外（乘在前面），与把分母写在求和外面
  `(∑ ...)/ (n : ℝ)` 是等价的（在 ℝ 上均为乘以 `n⁻¹`）；选择前者是为了
  逐字对应题面「$\frac{1}{n}$ 乘以和式」的书写顺序。
  如果直接内联，`p7_stmt` 等价于
  ```lean
  Tendsto
    (fun n : ℕ =>
      (1 / (n : ℝ)) *
        ∑ i ∈ Finset.Icc (1 : ℕ) n,
          Real.log (1 + 1 / (i : ℝ)) / Real.sin (1 / (i : ℝ)))
    atTop (𝓝 1)
  ```
- 自然对数 $\ln$ 用 `Real.log`（以 $e$ 为底）；正弦 $\sin$ 用 `Real.sin`
  （弧度制）；$\frac{1}{i}$ 用 `1 / (i : ℝ)`，自然数指标 `i`、`n` 均显式
  转换为实数 `(i : ℝ)`、`(n : ℝ)`。
- 求和 $\sum_{i=1}^n$ 用 `∑ i ∈ Finset.Icc (1 : ℕ) n, term i` 编码，
  求和指标取 `ℕ` 中的 $1,\dots,n$；不超过上界的指标类型为自然数 `ℕ`，
  被加项中的 `i` 在 `term` 内再转换为 `ℝ`。
- 本文件与仓库其他题目单元一样设置 `autoImplicit = false`
  （见 `lakefile.toml`），所有变量均显式标注类型：`fun n : ℕ => ...`、
  `Finset.Icc (1 : ℕ) n`。

## 极限值的独立核对（为何是 `1`）

1. 逐项极限：令 $x = 1/i \to 0^+$，则
   $$\frac{\ln(1+x)}{\sin x}
     = \frac{\ln(1+x)}{x}\cdot\frac{x}{\sin x}
     \longrightarrow 1 \cdot 1 = 1
   \quad (x \to 0),$$
   因为 $\ln(1+x)\sim x$ 且 $\sin x \sim x$。故 `term i → 1`（$i\to\infty$）。
   （数值感受：`term 1 ≈ 0.8237`、`term 2 ≈ 0.8457`、`term 10 ≈ 0.9547`、
   `term 100 ≈ 0.9951`，单调趋近 $1$。）
2. 由 Cesàro 平均性质：若数列 $a_i \to 1$，写 $a_i = 1 + \varepsilon_i$
   （$\varepsilon_i \to 0$），则
   $$\frac{1}{n}\sum_{i=1}^{n} a_i
     = 1 + \frac{1}{n}\sum_{i=1}^{n}\varepsilon_i \longrightarrow 1,
   $$
   其中尾部误差 $\left|\frac1n\sum_{i>N}\varepsilon_i\right| \le \sup_{i>N}
   |\varepsilon_i|$，有限个前项除以 $n$ 趋于 $0$。
   故原极限为 `1`。
3. 数值核对（仅作交叉验证，不作为证明）：$n = 10, 100, 1000, 10^5$ 时
   平均值依次约为 `0.9085`、`0.9800`、`0.9969`、`0.99995`，趋于 `1`。

## 陷阱排查

- **$n = 0$**：`Finset.Icc (1 : ℕ) 0 = ∅`，空和为 `0`；且 Lean 中
  `1 / (0 : ℝ) = 0`，于是 `avg 0 = 0 * 0 = 0`。该点只是 `ℕ → ℝ` 全函数
  在 `0` 处的取值，`atTop` 极限只关心充分大的 `n`（有限多个初始项不影响
  极限），故 `n = 0` 的约定值不改变命题真假。
- **$i = 0$**：求和范围是 `Finset.Icc (1 : ℕ) n`，最小指标为 `1`，
  `term 0` 从不出现在任何和式中。（作为全函数，
  `term 0 = Real.log (1 + 1 / 0) / Real.sin (1 / 0) = Real.log 1 / Real.sin 0
  = 0 / 0 = 0`，只是除零约定的附带值，无数学含义，也不影响 `avg`。）
- **分母与对数定义域**：对题面出现的所有 $i \ge 1$，有 $0 < 1/i \le 1$，
  从而 $1 + 1/i > 1$（`Real.log` 对正数取通常自然对数，不存在负数取对数
  或 `log 0` 问题），且 $0 < 1/i \le 1 < \pi/2$，故 $\sin(1/i) > 0$，
  分母不为零，被加项是通常意义下的良定义正实数。
- **实数转换**：`(i : ℝ)` 与 `(n : ℝ)` 均为显式强制转换；注意求和上界
  `n` 保持为 `ℕ`（`Finset.Icc (1 : ℕ) n`），平均因子 `1 / (n : ℝ)` 在实数
  中计算，不能误写成 `1 / n`（自然数整除，会截断为 `0` 或 `1`）。
- **极限滤子**：$n$ 是自然数指标，$n \to \infty$ 用 `atTop`
  （`Filter.atTop` on `ℕ`），不是 `atTop` on `ℝ` 或邻域滤子；
  目标为 `𝓝 1`，不是 `𝓝[≠] 1`。
- **单边/有限性**：这是数列极限而非函数极限或积分黎曼和；无需
  `Continuous`、`UniformContinuous` 等附加假设，也不涉及 $\varepsilon$-$\delta$
  陈述的显式展开。
- **不要写证明**：本文件只含 `abbrev p7_stmt : Prop`，不含任何证明声明
  或未完成的占位证明。
-/

/-- 第 7 题命题：求极限
$$\lim_{n\to\infty}\frac{1}{n}\sum_{i=1}^{n}
\frac{\ln(1+\frac{1}{i})}{\sin\frac{1}{i}} = 1.$$

编码为
`Tendsto (fun n : ℕ => avg n) atTop (𝓝 1)`，
其中 `avg n = (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) n,
Real.log (1 + 1 / (i : ℝ)) / Real.sin (1 / (i : ℝ))`
（定义见 `defs.lean`）。由 $\frac{\ln(1+x)}{\sin x}\to 1$（$x\to0$）得
逐项趋于 $1$，再由 Cesàro 平均性质得平均趋于 `1`。

`n = 0` 时 `avg 0 = 0`（空和与 `1 / 0 = 0`），对 `atTop` 极限无影响；
求和指标从 `1` 开始，`term 0` 不出现；对 $i \ge 1$ 分母 $\sin(1/i) > 0$
且对数自变量 $> 1$，无定义域问题。 -/
abbrev p7_stmt : Prop :=
  Tendsto (fun n : ℕ => avg n) atTop (𝓝 1)

end

end awesome_exams.ma101a.midterm.y2024_fall.p7
