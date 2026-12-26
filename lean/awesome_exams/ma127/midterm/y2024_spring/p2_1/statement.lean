module

public import awesome_exams.ma127.midterm.y2024_spring.p2_1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_1

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-1

原题面：螺旋线
$\mathbf r_1(t)=\cos t\,\mathbf i+\sin t\,\mathbf j+t\,\mathbf k$
和曲线 $\mathbf r_2(t)=(1+t)\,\mathbf i+8t^2\,\mathbf j+7t^3\,\mathbf k$
在点 $(1,0,0)$ 相交，它们在交点处的夹角为
$\underline{\quad\quad\quad}$。

答案：$\dfrac{\pi}{2}$。两曲线在 $t=0$ 处均经过 $(1,0,0)$，切向量为
$$\mathbf r_1'(0)=(0,1,1),\qquad \mathbf r_2'(0)=(1,0,0),$$
故
$$\cos\theta
 =\frac{\mathbf r_1'(0)\cdot\mathbf r_2'(0)}
   {|\mathbf r_1'(0)|\,|\mathbf r_2'(0)|}
 =\frac{0\cdot1+1\cdot0+1\cdot0}{\sqrt2\cdot1}=0,
$$
夹角 $\theta=\pi/2$。

形式化约定：
- `r1_21`,`r2_21`,`euclidNorm21` 见 `defs.lean`；
- 命题断言两曲线在 $t=0$ 经过 $(1,0,0)$，且两切向量夹角的余弦
  （按欧氏内积与欧氏范数 `euclidNorm21` 计算）等于 $\cos(\pi/2)=0$。
-/

/-- 第 2-1 题：螺旋线与曲线在 $(1,0,0)$ 处的夹角为 $\pi/2$。 -/
abbrev p2_1_stmt : Prop :=
  r1_21 0 = ![1, 0, 0] ∧
    r2_21 0 = ![1, 0, 0] ∧
    (∑ i : Fin 3, deriv r1_21 0 i * deriv r2_21 0 i) /
        (euclidNorm21 (deriv r1_21 0) * euclidNorm21 (deriv r2_21 0)) =
      Real.cos (Real.pi / 2)

end

end awesome_exams.ma127.midterm.y2024_spring.p2_1
