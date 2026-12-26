module

public import awesome_exams.ma127.final.y2025_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p8

@[expose] public section

/-!
# MA127 2025 春 期末 第八题

题面：计算线积分
$$\oint_C\left(\frac{\sin x}{1+x^2}-y\right)dx
 +(x-z+e^{y^2})\,dy
 +(x-y+\ln(1+2z^2))\,dz,$$
其中曲线 $C$ 由
$$\begin{cases}
x^2+y^2-2y=0,\\
x-y+z=2
\end{cases}$$
两曲面交线的方程组定义；从上方观察时逆时针方向为正方向。

独立核算：记 $F=(F_1,F_2,F_3)$，则
$$\nabla\times F
 =\left(\frac{\partial F_3}{\partial y}-\frac{\partial F_2}{\partial z},\
   \frac{\partial F_1}{\partial z}-\frac{\partial F_3}{\partial x},\
   \frac{\partial F_2}{\partial x}-\frac{\partial F_1}{\partial y}\right)
 =(-1-(-1),\ 0-1,\ 1-(-1))=(0,-1,2).$$
取平面 $z=2-x+y$ 上以 $C$ 为边界的圆盘
$S=\{(x,y,z)\mid x^2+y^2-2y\le0,\ z=2-x+y\}$，
其参数化 $\mathbf r(x,y)=(x,y,2-x+y)$ 的面元向量
$$\partial_x\mathbf r\times\partial_y\mathbf r=(1,0,-1)\times(0,1,1)=(1,-1,1)$$
的 $z$ 分量为正，与“从上方看逆时针”的正向一致（右手定则）。
于是
$$(\nabla\times F)\cdot(1,-1,1)=0\cdot1+(-1)(-1)+2\cdot1=3,$$
由 Stokes 公式（$S$ 在 $xy$ 平面投影为
$x^2+(y-1)^2\le1$，面积为 $\pi$），
$$\oint_C F\cdot d\mathbf r
 =\iint_S(\nabla\times F)\cdot\mathbf n\,dS
 =\iint_{x^2+(y-1)^2\le1}3\,dx\,dy=3\pi.$$

参考答案说明：其解中圆柱面不等式“$x^2+y^2\le2y$”正确，但平面方程误写为
“$x-y+2=2$”（应为 $x-y+z=2$）；其法向量、旋度点积及最终结果 $3\pi$
经独立核算正确。

命题同时断言：
1. `curve8` 在 $[0, 2\pi)$ 上双射精确覆盖交线 `intersectionCurve8`（满射且单圈遍历）；
2. 在 $xy$ 投影上绕圆心 $(0,1)$ 的有向角速度恒为正，即从上方看逆时针正向遍历；
3. 沿 $C$ 的正向线积分 `lineIntegral8 = 3 * Real.pi`。
-/

/-- 第八题：`curve8` 在 $[0,2\pi)$ 上双射覆盖两曲面交线且从上方看逆时针定向，
沿 $C$ 的正向线积分等于 $3\pi$。 -/
abbrev p8_stmt : Prop :=
  Set.BijOn curve8 (Set.Ico (0 : ℝ) (2 * Real.pi)) intersectionCurve8 ∧
    (∀ θ : ℝ,
      0 < curve8 θ 0 * deriv (fun t => curve8 t 1) θ -
        (curve8 θ 1 - 1) * deriv (fun t => curve8 t 0) θ) ∧
    lineIntegral8 = 3 * Real.pi

end

end awesome_exams.ma127.final.y2025_spring.p8
