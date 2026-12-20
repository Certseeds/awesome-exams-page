module

public import awesome_exams.ma117.final.y2020_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-5 题（填空题）

原题面：若 $f''(a)$ 存在且 $f'(a)\ne0$，则
$$\lim_{x\to a}\left(\frac1{f'(a)(x-a)}-\frac1{f(x)-f(a)}\right)
=\underline{\quad\quad}.$$

答案：$\frac{f''(a)}{2f'(a)^2}$。

命题 `p2_5_stmt` 断言该极限存在且等于 $\frac{f''(a)}{2f'(a)^2}$。
由于表达式在 $x=a$ 处分母为 $0$（Lean 中约定 $0/0=0$），极限使用
去心邻域滤子 `𝓝[≠] a`。
-/

/-- 第 2-5 题：$\lim_{x\to a}\bigl(\frac1{f'(a)(x-a)}-\frac1{f(x)-f(a)}\bigr)
=\frac{f''(a)}{2f'(a)^2}$。 -/
abbrev p2_5_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a : ℝ),
    TwiceDifferentiableAt2_5 f a →
    deriv f a ≠ 0 →
    Tendsto
      (fun x : ℝ => 1 / (deriv f a * (x - a)) - 1 / (f x - f a))
      (𝓝[≠] a)
      (𝓝 (deriv (deriv f) a / (2 * (deriv f a) ^ 2)))

end

end awesome_exams.ma117.final.y2020_fall.p2_5
