module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p7

@[expose] public section

/-!
# MA127 2020 春 期末 第 7 题的给定对象

原题面：求满足
$$\lim_{x\to0}\frac{\cos(\sin x)-\sqrt{1-x^2}}{x^a}=b
\qquad (b\ne0)$$
的实数 $a,b$。

说明：
- 分子记为 `num7 x`；
- 对实指数 $a$，Lean/Mathlib 的 `Real.rpow x a` 在 $x>0$ 为通常幂，
  在 $x<0$ 按复幂实部延拓为 $|x|^a\cos(\pi a)$。
  题面本身在 $x<0$ 对一般实指数 $a$ 并未严格定义幂；但因为极限要求
  $b\ne0$，从 $x>0$ 一侧即可确定 $a=4$，此时 $x^a$ 为通常整数幂 $x^4$
  （两侧一致），故形式化结果与题面一致。
-/

/-- 分子 $\cos(\sin x)-\sqrt{1-x^2}$。 -/
noncomputable def num7 (x : ℝ) : ℝ :=
  Real.cos (Real.sin x) - Real.sqrt (1 - x ^ 2)

/-- 极限表达式 $\dfrac{\cos(\sin x)-\sqrt{1-x^2}}{x^a}$。 -/
noncomputable def limitExpr7 (a x : ℝ) : ℝ :=
  num7 x / Real.rpow x a

end

end awesome_exams.ma127.final.y2020_spring.p7
