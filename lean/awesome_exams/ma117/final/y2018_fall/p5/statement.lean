module

public import awesome_exams.ma117.final.y2018_fall.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2018 秋 期末 第五题（参数极限）

原题面：For what values of $a$ and $b$ is
$$\lim_{x\to0}\left(\frac{\tan(2x)}{x^3}+\frac{a}{x^2}
  +\frac{\sin(bx)}{x}\right)=0\,?$$

计算：由泰勒展开
$$\tan(2x)=2x+\frac83x^3+O(x^5),\qquad
  \frac{\sin(bx)}{x}=b+O(x^2),$$
故
$$\frac{\tan(2x)}{x^3}+\frac{a}{x^2}+\frac{\sin(bx)}{x}
  =\frac{a+2}{x^2}+\left(\frac83+b\right)+O(x^2).$$
该式当 $x\to0$ 时极限存在且为 $0$，当且仅当 $a+2=0$ 且 $\frac83+b=0$，即
$$a=-2,\qquad b=-\frac83.$$

形式化约定：

- 含参数函数定义在 `defs.lean` 的 `F` 中；
- $x\to0$ 使用去心邻域 `𝓝[≠] 0`（避免 Lean 中除零取值干扰）；
- 命题断言对一切实数 $a,b$：
  `Tendsto (F a b) (𝓝[≠] 0) (𝓝 0) ↔ a = -2 ∧ b = -(8 / 3)`。
-/

/-- 第 5 题：$\lim_{x\to0}(\tan(2x)/x^3+a/x^2+\sin(bx)/x)=0$
当且仅当 $a=-2$ 且 $b=-8/3$。 -/
abbrev p5_stmt : Prop :=
  ∀ a b : ℝ,
    Tendsto (F a b) (𝓝[≠] 0) (𝓝 0) ↔
      a = (-2 : ℝ) ∧ b = (-(8 / 3) : ℝ)

end

end awesome_exams.ma117.final.y2018_fall.p5
