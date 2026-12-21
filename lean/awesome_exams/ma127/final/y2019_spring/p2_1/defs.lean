module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_1

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-1 的给定对象

四个级数的通项（原级数均从 $n=1$ 开始求和）：
- (A) $a_n=\dfrac{n^2}{2^n}$；
- (B) $b_n=\dfrac{1}{n^{1+1/n}}$；
- (C) $c_n=\dfrac{(-1)^n\ln n}{\sqrt n}$；
- (D) $d_n=\dfrac{(-1)^n(3+(-1)^n\cdot2)^n}{6^n}$。

在命题中，级数 $\sum_{n=1}^{\infty}$ 按通常部分和极限语义用
`Converges (fun n : ℕ => term (n + 1))` 表示，即
`Summable ... (SummationFilter.conditional ℕ)`；不采用对实数列等价于
绝对可和的默认 `Summable`，以正确涵盖条件收敛的选项 (C)。
-/

/-- 选项 (A) 的通项 $a_n=n^2/2^n$。 -/
noncomputable def termA (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / (2 : ℝ) ^ n

/-- 选项 (B) 的通项 $b_n=1/n^{1+1/n}$（实指数幂用 `Real.rpow`）。 -/
noncomputable def termB (n : ℕ) : ℝ :=
  1 / ((n : ℝ) ^ (1 + 1 / (n : ℝ)))

/-- 选项 (C) 的通项 $c_n=(-1)^n\ln n/\sqrt n$。 -/
noncomputable def termC (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Real.log (n : ℝ) / Real.sqrt (n : ℝ)

/-- 选项 (D) 的通项 $d_n=(-1)^n(3+(-1)^n\cdot2)^n/6^n$。 -/
noncomputable def termD (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (3 + (-1 : ℝ) ^ n * 2) ^ n / (6 : ℝ) ^ n

/-- 按通常级数（部分和极限）语义的收敛谓词：
`Summable s (SummationFilter.conditional ℕ)` 表示 $\sum s_n$ 条件收敛
（对任意级数即“部分和收敛”，不要求绝对可和）。 -/
noncomputable def Converges (s : ℕ → ℝ) : Prop :=
  Summable s (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.final.y2019_spring.p2_1
