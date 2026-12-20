module

public import awesome_exams.ma117.final.y2022_fall.p1_4.defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-4 题（选择题）

原题面：下列哪个反常积分发散？
(A) $\int_{-1}^{1}\ln|x|\,dx$，
(B) $\int_0^1\frac{e^x}{\sqrt{1-x}}\,dx$，
(C) $\int_0^{+\infty}\frac{1}{x^2}\,dx$，
(D) $\int_e^{+\infty}\frac{1}{x\ln^2x}\,dx$。

正确选项：(C) $\int_0^{+\infty}\frac{1}{x^2}\,dx$ 发散。

形式化约定：
- (A) 在 $(-1,1)$ 上被积函数 $\ln|x|\le0$，(B)、(C)、(D) 的被积函数非负，
  反常积分收敛等价于 `MeasureTheory.IntegrableOn`（Lebesgue 可积）；
  `p1_4_stmt` 对四项统一使用该编码。
- 对 (C)，命题断言 `¬ IntegrableOn (1/x^2) (0,+∞)`：由于被积函数在 $0$ 附近
  不可积，$\int_0^{+\infty}$ 发散。
-/

/-- 第 1-4 题：选项 (A)、(B)、(D) 的反常积分收敛而 (C) 发散
（对应选项 (C)）。 -/
abbrev p1_4_stmt : Prop :=
  MeasureTheory.IntegrableOn integrand1_4A (Set.Ioo (-1 : ℝ) 1) ∧
    MeasureTheory.IntegrableOn integrand1_4B (Set.Ioo (0 : ℝ) 1) ∧
    ¬ MeasureTheory.IntegrableOn integrand1_4C (Set.Ioi (0 : ℝ)) ∧
    MeasureTheory.IntegrableOn integrand1_4D (Set.Ioi (Real.exp 1))

end

end awesome_exams.ma117.final.y2022_fall.p1_4
