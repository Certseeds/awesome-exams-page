module

public import awesome_exams.ma212.final.y2023_spring.p2_8.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_8

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-8

原题面：设 $X_1,X_2,\cdots,X_n$ 为来自标准正态总体 $X\sim N(0,1)$ 的一个样本，
则 $C=\underline{\quad\quad\quad}$ 时，统计量
$$\frac{C(X_1+X_2+X_3+X_4)}{\sqrt{X_5^2+X_6^2}}$$
服从自由度为 $2$ 的 $t$ 分布。

独立计算：$X_1+\cdots+X_4\sim N(0,4)$，故
$Z=(X_1+\cdots+X_4)/2\sim N(0,1)$；且
$V=X_5^2+X_6^2\sim\chi^2(2)$，并与 $Z$ 独立（各 $X_i$ 独立）。
自由度为 $2$ 的 $t$ 变量为
$$T=\frac{Z}{\sqrt{V/2}}
=\frac{X_1+\cdots+X_4}{\sqrt{2}\sqrt{V}}
=\frac{\sqrt2}{2}\cdot\frac{X_1+\cdots+X_4}{\sqrt{V}}.$$
因此 $C=\frac{\sqrt2}{2}=\frac1{\sqrt2}$。答案：$\frac{\sqrt2}{2}$。
注：自由度 $2$ 的 $t$ 分布关于 $0$ 对称，故 $C=-\frac{\sqrt2}{2}$ 时统计量也
服从 $t(2)$；填空题标准答案取正值 $\frac{\sqrt2}{2}$，本命题即断言该正值成立。
-/

/-- 2-8 题：题给统计量服从自由度为 $2$ 的 $t$ 分布，当且仅当 $C=\pm\sqrt2/2$
（填空题标准答案取正值 $\frac{\sqrt2}{2}$）。 -/
abbrev p2_8_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 6 → Ω → ℝ),
    (∀ i : Fin 6, HasLaw (X i) (gaussianReal 0 1) P) →
    iIndepFun X P →
    ∀ c : ℝ,
      HasLaw (studentStat28 c X) studentT2Measure28 P ↔
        c = Real.sqrt 2 / 2 ∨ c = -(Real.sqrt 2 / 2)

end

end awesome_exams.ma212.final.y2023_spring.p2_8
