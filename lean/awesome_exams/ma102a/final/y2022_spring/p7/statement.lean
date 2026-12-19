module

public import awesome_exams.ma102a.final.y2022_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p7

@[expose] public section

/-!
# MA102a 2022 春 期末 第 7 题（本题满分 10 分）

原题面：计算曲线积分
$$\int_\Gamma\frac{y\,dx-x\,dy}{x^2+y^2},$$
其中 $\Gamma$ 为平面上的闭曲线
$x^2+4y^2-2\sqrt3\,x-1=0$，方向为逆时针方向。

形式化约定：

- `ellipse7` 是曲线点集；`ellipseCurve7` 是逆时针参数化
  $(\sqrt3+2\cos\theta,\sin\theta)$，$0\le\theta\le2\pi$（已覆盖整个 $\Gamma$）。
- `lineIntegral7` 在 `defs.lean` 中按第二型曲线积分的参数化公式严格定义。
- 结论为 $-2\pi$。
-/

/-- 第 7 题命题：沿 $\Gamma$ 逆时针方向的曲线积分等于 $-2\pi$。 -/
abbrev p7_stmt : Prop :=
  lineIntegral7 = -(2 * Real.pi)

end

end awesome_exams.ma102a.final.y2022_spring.p7
