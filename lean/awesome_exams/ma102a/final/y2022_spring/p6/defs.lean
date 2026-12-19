module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p6

@[expose] public section

/-!
# MA102a 2022 春 期末 第 6 题的曲面与向量场

原题面：计算
$$I=\iint_\Sigma x^2\,dy\,dz+y^2\,dz\,dx+z^2\,dx\,dy,$$
其中 $\Sigma$ 是由曲面 $z=\sqrt{x^2+y^2}$ 和平面 $z=1$ 围成的三维有界区域的
表面外侧。

严格参数化约定（向量场 $\mathbf F=(x^2,y^2,z^2)$ 与外侧法向面元）：

- 侧面（锥面 $z=\sqrt{x^2+y^2}$，$0\le r\le1$，$0\le\theta\le2\pi$）：
  参数化 $\mathbf p(r,\theta)=(r\cos\theta,r\sin\theta,r)$，
  面向区域外侧的法向面元由参数偏导叉积
  $$\partial_\theta\mathbf p\times\partial_r\mathbf p
   =(r\cos\theta,r\sin\theta,-r)\,dr\,d\theta$$
  给出。（$\partial_r\mathbf p\times\partial_\theta\mathbf p$ 指向区域内部，故取反向。）
- 顶面（圆盘 $z=1$，$x^2+y^2\le1$）：
  参数化 $\mathbf p(r,\theta)=(r\cos\theta,r\sin\theta,1)$，
  外侧法向面元由参数偏导叉积
  $$\partial_r\mathbf p\times\partial_\theta\mathbf p
   =(0,0,r)\,dr\,d\theta$$
  给出。
- 三个分量上的参数偏导使用 `deriv` 对参数切片求导，再由三维叉积 `cross3`
  组合成有向面积元向量；参数化本身对应 `conePatch6`、`diskPatch6`。
- 两个参数片均覆盖对应曲面（除零测边界集），方向均为外侧，故总通量为
  `flux6`。第二型曲面积分等于向量场与有向外法向面元的点积在参数域上的积分。
-/

/-- 向量场 $\mathbf F(x,y,z)=(x^2,y^2,z^2)$。 -/
def vecField6 (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 ^ 2, p.2.1 ^ 2, p.2.2 ^ 2)

/-- 锥面侧面参数化 $\mathbf p(r,\theta)=(r\cos\theta,r\sin\theta,r)$。 -/
noncomputable def conePatch6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ, r)

/-- $\mathbb R^3$ 中两个向量的叉积。 -/
def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- 锥面参数化对第一个参数 $r$ 的偏导向量 $\partial_r\mathbf p$。 -/
noncomputable def conePartialR6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun s : ℝ => (conePatch6 s θ).1) r,
   deriv (fun s : ℝ => (conePatch6 s θ).2.1) r,
   deriv (fun s : ℝ => (conePatch6 s θ).2.2) r)

/-- 锥面参数化对第二个参数 $\theta$ 的偏导向量 $\partial_\theta\mathbf p$。 -/
noncomputable def conePartialTheta6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun t : ℝ => (conePatch6 r t).1) θ,
   deriv (fun t : ℝ => (conePatch6 r t).2.1) θ,
   deriv (fun t : ℝ => (conePatch6 r t).2.2) θ)

/-- 锥面外侧有向面元向量 $\partial_\theta\mathbf p\times\partial_r\mathbf p$。 -/
noncomputable def coneNormal6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  cross3 (conePartialTheta6 r θ) (conePartialR6 r θ)

/-- 顶面圆盘参数化 $\mathbf p(r,\theta)=(r\cos\theta,r\sin\theta,1)$。 -/
noncomputable def diskPatch6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ, 1)

/-- 顶面圆盘参数化对第一个参数 $r$ 的偏导向量 $\partial_r\mathbf p$。 -/
noncomputable def diskPartialR6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun s : ℝ => (diskPatch6 s θ).1) r,
   deriv (fun s : ℝ => (diskPatch6 s θ).2.1) r,
   deriv (fun s : ℝ => (diskPatch6 s θ).2.2) r)

/-- 顶面圆盘参数化对第二个参数 $\theta$ 的偏导向量 $\partial_\theta\mathbf p$。 -/
noncomputable def diskPartialTheta6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun t : ℝ => (diskPatch6 r t).1) θ,
   deriv (fun t : ℝ => (diskPatch6 r t).2.1) θ,
   deriv (fun t : ℝ => (diskPatch6 r t).2.2) θ)

/-- 顶面外侧有向面元向量 $\partial_r\mathbf p\times\partial_\theta\mathbf p$。 -/
noncomputable def diskNormal6 (r θ : ℝ) : ℝ × ℝ × ℝ :=
  cross3 (diskPartialR6 r θ) (diskPartialTheta6 r θ)

/-- $\mathbb R^3$ 中两个向量的点积。 -/
def vdot3 (p q : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- 第 6 题的曲面积分（通量）：
锥面侧面与顶面按外侧方向的第二型曲面积分之和。 -/
noncomputable def flux6 : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (0 : ℝ)..1,
        vdot3 (vecField6 (conePatch6 r θ)) (coneNormal6 r θ)) +
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (0 : ℝ)..1,
        vdot3 (vecField6 (diskPatch6 r θ)) (diskNormal6 r θ))

end

end awesome_exams.ma102a.final.y2022_spring.p6
