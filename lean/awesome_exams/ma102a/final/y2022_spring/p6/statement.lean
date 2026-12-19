module

public import awesome_exams.ma102a.final.y2022_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p6

@[expose] public section

/-!
# MA102a 2022 春 期末 第 6 题（本题满分 10 分）

原题面：计算
$$I=\iint_\Sigma x^2\,dy\,dz+y^2\,dz\,dx+z^2\,dx\,dy,$$
其中 $\Sigma$ 是由曲面 $z=\sqrt{x^2+y^2}$ 和平面 $z=1$ 围成的三维有界区域的
表面外侧。

形式化约定：

- `flux6` 在 `defs.lean` 中按外侧有向参数曲面严格定义；它表示上述第二型曲面积分。
- 结论为该积分等于 $\frac{\pi}{2}$。
-/

/-- 第 6 题命题：$\Sigma$ 上的曲面积分等于 $\pi/2$。 -/
abbrev p6_stmt : Prop :=
  flux6 = Real.pi / 2

end

end awesome_exams.ma102a.final.y2022_spring.p6
