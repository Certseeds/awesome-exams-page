module

public import awesome_exams.ma127.final.y2019_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p7

@[expose] public section

/-!
# MA127 2019 春 期末 第 7 题

原题面：求抛物线 $y=x^2$ 在 $x=1$ 处的密切圆方程。

计算：在 $x=1$ 处 $y'=2x=2$，$y''=2$，
$$\kappa=\frac{2}{(1+4)^{3/2}}=\frac{2}{5\sqrt5},\qquad
  R=\frac1\kappa=\frac{5\sqrt5}{2}.$$
凹侧单位法向量为 $\frac{(-2,1)}{\sqrt5}$，故圆心
$$(1,1)+\frac{5\sqrt5}{2}\cdot\frac{(-2,1)}{\sqrt5}
  =(-4,\frac72).$$
密切圆方程为
$$(x+4)^2+\left(y-\frac72\right)^2=\frac{125}{4}.$$

形式化约定：
- `curvatureGraph7`、`osculatingCenter7`、`osculatingRadius7`、`OnCircle7`
  定义在 `defs.lean`，其中曲率按标准公式
  $\kappa=|f''|/(1+f'^2)^{3/2}$ 定义，法向取凹侧（向上法向）；
- 命题断言圆心为 $(-4,7/2)$、半径为 $5\sqrt5/2$，并等价地给出圆方程
  $(x+4)^2+(y-7/2)^2=125/4$；
- 说明：参考答案中切向量导数第一分量分母排版为 $(1+4)^{3/2}$（应为
  $(1+4t^2)^{3/2}$），属中间式笔误；其最终曲率、半径、圆心与圆方程经
  独立核算均正确。
-/

/-- 第 7 题：抛物线 $y=x^2$ 在 $x=1$ 处的密切圆圆心为 $(-4,7/2)$、
半径为 $5\sqrt5/2$，圆方程为 $(x+4)^2+(y-7/2)^2=125/4$。 -/
abbrev p7_stmt : Prop :=
  osculatingCenter7 parabola7 1 = ((-4 : ℝ), (7 / 2 : ℝ)) ∧
  osculatingRadius7 parabola7 1 = 5 * Real.sqrt 5 / 2 ∧
  ∀ p : ℝ × ℝ,
    OnCircle7 (osculatingCenter7 parabola7 1)
        (osculatingRadius7 parabola7 1) p ↔
      (p.1 + 4) ^ 2 + (p.2 - (7 / 2 : ℝ)) ^ 2 = (125 / 4 : ℝ)

end

end awesome_exams.ma127.final.y2019_spring.p7
