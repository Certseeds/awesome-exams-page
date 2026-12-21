module

public import awesome_exams.ma127.final.y2019_spring.p12.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p12

@[expose] public section

/-!
# MA127 2019 春 期末 第 12 题

原题面：求向量场
$$\mathbf F=(6x+y)\,\mathbf i-(x+z)\,\mathbf j+4yz\,\mathbf k$$
穿过区域 $D$ 边界的向外通量，其中 $D$ 是第一卦限中由锥面
$z=\sqrt{x^2+y^2}$、柱面 $x^2+y^2=1$ 及坐标平面围成的区域。

独立核算（与参考答案一致）：
$$\nabla\cdot\mathbf F=6+4y.$$
在柱坐标 $D=\{0\le\theta\le\pi/2,\ 0\le r\le1,\ 0\le z\le r\}$ 下，
$$\iiint_D(6+4y)\,dV
  =\int_0^{\pi/2}\int_0^1\int_0^r
    (6+4r\sin\theta)\,r\,dz\,dr\,d\theta
  =\int_0^{\pi/2}(2+\sin\theta)\,d\theta
  =\pi+1.$$
各边界曲面（见 `defs.lean`）的向外通量逐项直接计算也得到
$$0+\frac12-\frac13+\left(\frac{3\pi}2-\frac12\right)
  +\left(-\frac{\pi}2+\frac43\right)=\pi+1.$$

形式化约定：
- 外法向有向面积元由参数偏导叉积定义（见 `defs.lean`），
  通量 `flux12` 为五块边界曲面通量之和；
- 命题断言该向外通量为 $\pi+1$。
-/

/-- 第 12 题：$\mathbf F$ 穿过 $D$ 边界的向外通量为 $\pi+1$。 -/
abbrev p12_stmt : Prop :=
  flux12 = Real.pi + 1

end

end awesome_exams.ma127.final.y2019_spring.p12
