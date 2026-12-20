module

public import awesome_exams.ma117.final.y2019_fall.p1_2.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_2

@[expose] public section

/-!
# 第 1(2) 题（判断题，结论为真）

原陈述：若 $f$ 在 $\mathbb{R}$ 上连续，则
$\int_0^a f(a-x)\,dx=\int_0^a f(x)\,dx$。
由换元 $u=a-x$ 对任意实数 $a$（包括 $a<0$ 的有向积分情形）成立。
-/

/-- 第 1(2) 题命题：连续函数在区间 $[0,a]$ 上的积分在反射换元
$x\mapsto a-x$ 下不变。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (a : ℝ) (f : ℝ → ℝ), Continuous f →
    (∫ x in (0 : ℝ)..a, f (a - x)) = ∫ x in (0 : ℝ)..a, f x

end

end awesome_exams.ma117.final.y2019_fall.p1_2
