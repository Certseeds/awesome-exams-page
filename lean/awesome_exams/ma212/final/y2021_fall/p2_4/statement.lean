module

public import awesome_exams.ma212.final.y2021_fall.p2_4.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-4

原题面：设随机变量 $X$ 和 $Y$ 的相关系数为 $0.9$，若 $z=X-0.4$，则 $Y$ 和
$z$ 的相关系数为 ______。

独立核算与答案：相关系数在自变量的正比例平移下不变（本题平移常数为
$0.4=\frac25$），故
$$\rho(Y,X-0.4)=\frac{\operatorname{Cov}(Y,X-0.4)}
{\sqrt{\operatorname{Var}(Y)\operatorname{Var}(X-0.4)}}
=\frac{\operatorname{Cov}(Y,X)}{\sqrt{\operatorname{Var}(Y)\operatorname{Var}(X)}}
=\rho(X,Y)=0.9.$$
答案为 $0.9=\frac{9}{10}$。
-/

/-- 2-4 题：若 $\rho(X,Y)=\frac9{10}$，则 $\rho(Y,X-\frac25)=\frac9{10}$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    MemLp X 2 μ → MemLp Y 2 μ →
    corrCoeff μ X Y = (9 : ℝ) / 10 →
    corrCoeff μ Y (fun ω : Ω => X ω - (2 : ℝ) / 5) = (9 : ℝ) / 10

end

end awesome_exams.ma212.final.y2021_fall.p2_4
