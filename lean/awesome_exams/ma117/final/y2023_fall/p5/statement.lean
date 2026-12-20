module

public import awesome_exams.ma117.final.y2023_fall.p5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p5

@[expose] public section

/-!
# MA117 2023 秋 期末 第五题（一阶线性微分方程初值问题）

原题面：求解一阶线性常微分方程
$$\frac{dy}{dx}+xy=x^3,\qquad y(0)=-6.$$

计算：方程等价于 $y'+xy=x^3$。积分因子为
$\mu(x)=e^{x^2/2}$，两边乘以 $\mu$ 得
$$\frac{d}{dx}\left(y e^{x^2/2}\right)
  =x^3 e^{x^2/2}.$$
令 $u=x^2/2$，$du=x\,dx$，则
$$\int x^3 e^{x^2/2}\,dx
  =\int 2u e^u\,du
  =2(u-1)e^u+C
  =(x^2-2)e^{x^2/2}+C.$$
故通解为
$$y=x^2-2+C e^{-x^2/2}.$$
代入 $y(0)=-2+C=-6$ 得 $C=-4$，特解为
$$y=x^2-2-4e^{-x^2/2}.$$
直接验证：
$$y'+xy
  =\bigl(2x+4x e^{-x^2/2}\bigr)
    +x\bigl(x^2-2-4e^{-x^2/2}\bigr)
  =x^3.$$

形式化约定：
- 特解定义在 `defs.lean` 的 `sol5` 中；
- 命题断言：
  1. `sol5` 满足微分方程（写作
     `HasDerivAt sol5 (x^3 - x * sol5 x) x`，等价于
     $\frac{dy}{dx}+xy=x^3$）对所有 $x\in\mathbb R$；
  2. `sol5 0 = -6`；
  3. 唯一性：任意满足该微分方程所有 $x$ 成立且 $y(0)=-6$ 的函数 $y$
     必满足 $y x = sol5 x$ 对所有 $x$。
-/

/-- 第 5 题：初值问题 $y'+xy=x^3$、$y(0)=-6$ 的唯一解为
$y=x^2-2-4e^{-x^2/2}$。 -/
abbrev p5_stmt : Prop :=
  (∀ x : ℝ, HasDerivAt sol5 (x ^ 3 - x * sol5 x) x) ∧
    sol5 0 = -6 ∧
    (∀ y : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt y (x ^ 3 - x * y x) x) →
      y 0 = -6 →
      ∀ x : ℝ, y x = sol5 x)

end

end awesome_exams.ma117.final.y2023_fall.p5
