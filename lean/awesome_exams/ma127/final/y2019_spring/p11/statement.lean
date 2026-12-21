module

public import awesome_exams.ma127.final.y2019_spring.p11.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p11

@[expose] public section

/-!
# MA127 2019 春 期末 第 11 题

原题面：计算
$$\iint_S \nabla\times(4x\,\mathbf j)\cdot\mathbf n\,d\sigma,$$
其中 $S$ 为半球面 $x^2+y^2+z^2=16,\ z\ge0$，法向量 $\mathbf n$ 指向远离
原点的方向。

独立核算（见 `defs.lean` 的详细说明）：
$$\nabla\times(4x\,\mathbf j)=4\mathbf k,$$
在半径 $4$ 的上半球面上 $\mathbf n=(x,y,z)/4$，故
$4\mathbf k\cdot\mathbf n=4\cdot z/4=z$，于是
$$\iint_S z\,d\sigma
  =\int_0^{2\pi}\int_0^{\pi/2}
    (4\cos\varphi)\,16\sin\varphi\,d\varphi\,d\theta
  =64\pi.$$
参考答案把 $\mathbf n$ 误作常向量 $\mathbf k$（并误写
$4\iint_Sd\sigma=64\pi$；半球面积实为 $32\pi$），但最终数值 $64\pi$
与正确计算一致。

形式化约定：
- 向量场、旋度、上半球面参数化与外法向面积元定义在 `defs.lean`；
- 命题断言通量积分 `flux11` 等于 $64\pi$。
-/

/-- 第 11 题：$\iint_S \nabla\times(4x\,\mathbf j)\cdot\mathbf n\,d\sigma
=64\pi$，其中 $S$ 为半径 $4$ 的上半球面、$\mathbf n$ 指向外侧。 -/
abbrev p11_stmt : Prop :=
  flux11 = 64 * Real.pi

end

end awesome_exams.ma127.final.y2019_spring.p11
