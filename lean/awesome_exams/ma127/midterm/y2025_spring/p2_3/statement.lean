module

public import awesome_exams.ma127.midterm.y2025_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_3

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-3

原题面：螺旋线
$$\mathbf r(t)=(a\cos t)\,\mathbf i+(a\sin t)\,\mathbf j+(bt)\,\mathbf k,
\quad a,b\ge0,\quad a^2+b^2\ne0$$
在任何一点的曲率为 $\underline{\quad\quad\quad}$。

答案：$\dfrac{a}{a^2+b^2}$（无答案文件，主代理演算核定）。

形式化约定：
- `vel23`,`acc23`,`eNorm23`,`curv23` 见 `defs.lean`；
- 曲率按标准公式
  $\kappa=\frac{|\mathbf r'(t)\times\mathbf r''(t)|}{|\mathbf r'(t)|^3}$
  定义，范数使用显式欧氏范数 `eNorm23`；
- 命题断言对 $a,b\ge0$、$a^2+b^2\ne0$ 及任意 $t$，
  `curv23 a b t = a / (a^2+b^2)`。
-/

/-- 第 2-3 题：螺旋线的曲率恒为 $\dfrac{a}{a^2+b^2}$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ a b t : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≠ 0 →
    curv23 a b t = a / (a ^ 2 + b ^ 2)

end

end awesome_exams.ma127.midterm.y2025_spring.p2_3
