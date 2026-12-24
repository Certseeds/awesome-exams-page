module

public import awesome_exams.ma212.final.y2022_fall.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_2

open MeasureTheory Set

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-2

原题面：已知随机变量 $X\sim N(2,\sigma^2)$，且有 $P(2<X<4)=0.3$，
则 $P(X<0)=\underline{\quad\quad\quad}$。

独立计算与答案：由关于均值 $2$ 的对称性 $P(0<X<2)=P(2<X<4)=0.3$，
且 $P(X<2)=1/2$，所以 $P(X<0)=1/2-0.3=0.2=\dfrac15$。

形式化约定：命题断言对任意 $\sigma>0$，若 $N(2,\sigma^2)$ 在 $(2,4)$ 上
的概率为 $3/10$，则在 $(-\infty,0)$ 上的概率为 $1/5$。
-/

/-- 填空题 2-2：$P(2<X<4)=0.3$ 时 $P(X<0)=1/5$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ σ : ℝ, 0 < σ →
    (normalWithVariance 2 σ).real (Set.Ioo 2 4) = 3 / 10 →
    (normalWithVariance 2 σ).real (Set.Iio 0) = 1 / 5

end

end awesome_exams.ma212.final.y2022_fall.p2_2
