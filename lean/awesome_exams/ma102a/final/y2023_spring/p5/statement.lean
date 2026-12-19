module

public import awesome_exams.ma102a.final.y2023_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p5

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA102a 2023 春 期末 第 5 题

原题面：计算曲面积分
$\iint_\Sigma(x^2+3z)\,dydz+(xy^2+yz^2)\,dzdx$，
其中 $\Sigma$ 为球面 $x^2+y^2+z^2=1$ 位于 $z\ge0$ 部分的上侧
（即其法向量与 $z$ 轴正向夹角不超过 $\frac\pi2$）。

形式化约定：

- 上半球面用球坐标参数化；有向面积向量元由参数偏导叉积
  $r_\varphi\times r_\theta=(\partial_\varphi r)\times(\partial_\theta r)$ 定义，
  曲面积分按 `defs.lean` 中的迭代积分定义（证明中将推出其等于
  $\sin\varphi\,r(\theta,\varphi)$）。
- 命题为积分值等于 $\frac{2\pi}{15}$。
-/

/-- 第 5 题：该曲面积分等于 $\frac{2\pi}{15}$。 -/
abbrev p5_stmt : Prop :=
  flux5 = 2 * Real.pi / 15

end

end awesome_exams.ma102a.final.y2023_spring.p5
