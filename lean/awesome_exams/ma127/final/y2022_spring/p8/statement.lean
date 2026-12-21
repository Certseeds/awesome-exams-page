module

public import awesome_exams.ma127.final.y2022_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p8

@[expose] public section

/-!
# MA127 2022 春 期末 第八题

题面：计算 $\oint_C \mathbf F\cdot d\mathbf r$，其中
$\mathbf F=(y^2+e^{e^x})\mathbf i+(xy+\cos y)\mathbf j+xz\,\mathbf k$，
$C$ 为柱面 $x^2+y^2=4y$ 与平面 $y=z$ 的交线，从上方看为逆时针方向。

注意 $\nabla\times\mathbf F=(0,-z,-y)$。取 $S$ 为平面 $z=y$ 上被 $C$ 围成的椭圆盘，
按定向上侧法向量元可取 $\mathbf n\,d\sigma=(0,-1,1)\,dA$，则
$$\oint_C\mathbf F\cdot d\mathbf r
 =\iint_S(\nabla\times\mathbf F)\cdot\mathbf n\,d\sigma
 =\iint_S(z-y)\,dA=0,$$
因为在 $S$ 上恒有 $z=y$。
-/

/-- 第八题：参数曲线 `curve8` 落在柱面 $x^2+y^2=4y$ 与平面 $y=z$ 的交线上，且曲线积分等于 $0$。 -/
abbrev p8_stmt : Prop :=
  (∀ θ : ℝ,
    curve8 θ 0 ^ 2 + curve8 θ 1 ^ 2 = 4 * curve8 θ 1 ∧
      curve8 θ 1 = curve8 θ 2) ∧
    lineIntegral8 = 0

end

end awesome_exams.ma127.final.y2022_spring.p8
