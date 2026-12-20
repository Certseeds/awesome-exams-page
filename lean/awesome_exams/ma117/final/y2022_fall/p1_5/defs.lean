module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-5 题（选择题）的给定对象

原题面：设 $a<0<b$，$f$ 在 $(a,b)$ 上连续，定义
$$F(x)=\begin{cases}\dfrac{\int_0^x f(t)\,dt}{x},&x\ne0,\\ 0,&x=0.\end{cases}$$
下列哪个说法一定正确？
(A) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 不连续；
(B) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 连续；
(C) $F$ 在 $(a,b)$ 上不可导且 $F$ 在 $x=0$ 连续；
(D) 以上说法都不对。

关键分析：记 $G(x)=\int_0^x f(t)\,dt$。因 $f$ 在 $(a,b)$ 连续且 $0\in(a,b)$，
$G$ 在 $(a,b)$ 可导且 $G'(x)=f(x)$，特别地
$$\lim_{x\to0}F(x)=\lim_{x\to0}\frac{G(x)}x=G'(0)=f(0),$$
但题面给定 $F(0)=0$。除非 $f(0)=0$，$F$ 在 $0$ 不连续，因此 (A)、(B)、(C)
都不可能对任意连续 $f$ 成立：
- 取 $f\equiv1$：$F(x)=1$（$x\ne0$），$F(0)=0$，$F$ 在 $0$ 间断，故 $F$ 不可导，
  (A)、(B) 不成立（(C) 也因 $F$ 在 $0$ 不连续而不成立）。
- 取 $f\equiv0$：$F\equiv0$，处处可导且 $F'\equiv0$ 连续，故 (A)、(C) 不成立
  （而 (B) 对此 $f$ 成立，但并非对所有 $f$ 成立）。
- 即使 $f(0)=0$，仅由连续性也不能保证 $F$ 在 $0$ 可导：例如 $f(t)=\sqrt{|t|}$
  给出 $G(x)=\pm\frac23|x|^{3/2}$（随符号），$G(x)/x^2\to\pm\infty$，故 $F$
  在 $0$ 不可导，(B) 不成立。
因此三项 (A)-(C) 均非“一定正确”，正确选项为 (D)。

形式化约定：`OptionA1_5`、`OptionB1_5`、`OptionC1_5` 分别编码 (A)(B)(C)；
`p1_5_stmt` 断言对任意 $a<0<b$ 每个选项都存在满足题设的连续函数 $f$ 使其不成立，
即 (D) “以上都不一定正确”。
-/

/-- 第 1-5 题的函数 $F$：$x\ne0$ 时为 $\frac1x\int_0^x f(t)dt$，$x=0$ 时为 $0$。 -/
noncomputable def F1_5 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (∫ t in (0 : ℝ)..x, f t) / x

/-- 选项 (A)：$F$ 在 $(a,b)$ 上可导且 $F'$ 在 $0$ 不连续。 -/
def OptionA1_5 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (F1_5 f) x) ∧
    ¬ ContinuousAt (deriv (F1_5 f)) 0

/-- 选项 (B)：$F$ 在 $(a,b)$ 上可导且 $F'$ 在 $0$ 连续。 -/
def OptionB1_5 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (F1_5 f) x) ∧
    ContinuousAt (deriv (F1_5 f)) 0

/-- 选项 (C)：$F$ 在 $(a,b)$ 上不可导且 $F$ 在 $0$ 连续。 -/
def OptionC1_5 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ¬ (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (F1_5 f) x) ∧
    ContinuousAt (F1_5 f) 0

end

end awesome_exams.ma117.final.y2022_fall.p1_5
