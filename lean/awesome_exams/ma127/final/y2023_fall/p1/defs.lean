module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p1

@[expose] public section

/-!
# MA127 2023 秋 期末 第一题的给定对象

题面：判断下列极限是否存在：
(A) $\lim\limits_{(x,y)\to(1,2)}\dfrac{\ln(1-x+xy)}{x-1}$；
(B) $\lim\limits_{(x,y)\to(0,0)}(x+y)^{x+y+xy}$
（题面此处笔误写作 $x\to(0,0)$）。

建模说明：
- 对 (A)，分母 $x-1$ 在整条直线 $x=1$ 上为零（奇异集为直线 $x=1$），且对数要求
  $1-x+xy>0$；因此用自然定义域 `domainA1 = {p | p.1 ≠ 1 ∧ 0 < 1 - p.1 + p.1 * p.2}`
  限制极限的趋近方式，避免在直线 $x=1$ 上依赖 Lean 的除法约定 `a / 0 = 0`。
- 对 (B)，一般实指数幂 $(x+y)^{x+y+xy}$ 的自然定义域为底数 $x+y>0$
  （负底数的实数幂在初等实分析中没有通常定义），
  因此用 `domainB1 = {x+y>0}` 限制极限的趋近方式，并使用 `Real.rpow`；
  在正底数上它等于 $\exp((x+y+xy)\ln(x+y))$。
-/

/-- (A) 中的二元函数 $\dfrac{\ln(1-x+xy)}{x-1}$。 -/
noncomputable def fA1 (p : ℝ × ℝ) : ℝ :=
  Real.log (1 - p.1 + p.1 * p.2) / (p.1 - 1)

/-- (A) 中二元函数的自然定义域 $\{(x,y): x\ne 1 \land 1-x+xy>0\}$。 -/
def domainA1 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ≠ 1 ∧ 0 < 1 - p.1 + p.1 * p.2}

/-- (B) 中的二元函数 $(x+y)^{x+y+xy}$。 -/
noncomputable def fB1 (p : ℝ × ℝ) : ℝ :=
  (p.1 + p.2) ^ (p.1 + p.2 + p.1 * p.2)

/-- (B) 中实指数幂的自然定义域 $\{(x,y):x+y>0\}$。 -/
def domainB1 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 + p.2}

end

end awesome_exams.ma127.final.y2023_fall.p1
