module

public import awesome_exams.ma212.final.y2023_spring.p2_4.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-4

原题面：随机变量 $X$ 和 $Y$ 满足 $D(X)=D(Y)=D(X+Y)\ne0$，则相关系数
$\rho_{XY}=\underline{\quad\quad\quad}$。

独立计算：记 $v=D(X)=D(Y)=D(X+Y)\ne0$。由
$D(X+Y)=D(X)+D(Y)+2\operatorname{Cov}(X,Y)$，得
$$v=v+v+2\operatorname{Cov}(X,Y)\implies
\operatorname{Cov}(X,Y)=-\frac v2.$$
于是
$$\rho_{XY}=\frac{\operatorname{Cov}(X,Y)}
{\sqrt{D(X)}\sqrt{D(Y)}}
=\frac{-v/2}{v}=-\frac12.$$
答案：$-\frac12$。
-/

/-- 2-4 题：若 $D(X)=D(Y)=D(X+Y)=v\ne0$，则相关系数 $\rho_{XY}=-1/2$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ),
    MemLp X 2 P → MemLp Y 2 P →
    variance X P = variance Y P →
    variance X P = variance (fun ω : Ω => X ω + Y ω) P →
    variance X P ≠ 0 →
    corr24 P X Y = -(1 / 2 : ℝ)

end

end awesome_exams.ma212.final.y2023_spring.p2_4
