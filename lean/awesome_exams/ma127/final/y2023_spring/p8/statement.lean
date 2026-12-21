module

public import awesome_exams.ma127.final.y2023_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p8

@[expose] public section

/-!
# MA127 2023 春 期末 第八题

题面：设曲面 $S$ 是椭圆抛物面 $z=x^{2}+4y^{2}$ 在平面 $z=1$ 下方的部分，
曲面 $S$ 的内法向量 $n$（即正 $k$ 分量的法向量）为定向，计算
$\iint_{S}\nabla\times F\cdot n\,d\sigma$，其中
$$F=\left(y+x^{2}\ln(x^{4}+1)\right)\mathbf i
 +\left(e^{\sin y}-xz\right)\mathbf j
 +\left(xz^{2}+\cos(z^{2}+1)\right)\mathbf k.$$

独立计算：$\nabla\times F=(x,\ -z^2,\ -z-1)$。
参数化 $(x,y,z)=(r\cos\theta,\frac r2\sin\theta,r^2)$，面元向量
$\partial_r\mathbf r\times\partial_\theta\mathbf r
=(-r^2\cos\theta,\ -2r^2\sin\theta,\ r/2)$（正 $k$ 分量），故被积函数为
$$r\cos\theta(-r^2\cos\theta)+(-r^4)(-2r^2\sin\theta)
 +(-r^2-1)\frac r2
=-r^3\cos^2\theta+2r^6\sin\theta-\frac{r^3+r}{2}.$$
先对 $\theta\in[0,2\pi]$ 积分得 $-\pi(2r^3+r)$，再对 $r\in[0,1]$ 积分得
$-\pi$。故结果为 $-\pi$。
（用 Stokes 公式同样得
$\iint_\Sigma (0,0,1)\cdot\nabla\times F\,d\sigma
=\iint_\Sigma (-z-1)|_{z=1}\,d\sigma=-2\cdot\frac\pi2=-\pi$，
其中 $\Sigma$ 为平面 $z=1$ 上椭圆 $x^2+4y^2\le1$。）
-/

/-- 第八题：`surface8` 落在抛物面 $z=x^2+4y^2\le1$ 上，`normal8` 的 $k$ 分量在
$(0,1]$ 上严格为正，且该旋度通量为 $-\pi$。 -/
abbrev p8_stmt : Prop :=
  (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
    surface8 r θ 2 = surface8 r θ 0 ^ 2 + 4 * surface8 r θ 1 ^ 2 ∧
      surface8 r θ 2 ≤ 1) ∧
    (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ : ℝ, 0 < normal8 r θ 2) ∧
      surfaceIntegral8 = -Real.pi

end

end awesome_exams.ma127.final.y2023_spring.p8
