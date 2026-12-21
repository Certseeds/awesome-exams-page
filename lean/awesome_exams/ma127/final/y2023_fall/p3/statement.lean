module

public import awesome_exams.ma127.final.y2023_fall.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p3

@[expose] public section

/-!
# MA127 2023 秋 期末 第三题

题面：设 $n$ 是曲面 $3x^2+y^2+z^2=3$ 指向内部的单位法向量，
求函数
$$f(x,y,z)=\frac{\sqrt{x^2+y^2+z^2}}{(y+z+1)^2}$$
在点 $(1,0,0)$ 沿方向 $n$ 的方向导数。

独立核算：点 $P=(1,0,0)$ 满足 $3(1)^2=3$，在曲面上。
令 $F=3x^2+y^2+z^2-3$，则
$\nabla F=(6x,2y,2z)$，$\nabla F(P)=(6,0,0)$，外单位法向量为 $(1,0,0)$，
故指向内部的单位法向量为 $n=(-1,0,0)$。
也可直接计算 $f$ 的梯度：
$$\nabla f(P)=\left(\frac{x}{\sqrt{x^2+y^2+z^2}(y+z+1)^2},
  \frac{y}{\sqrt{x^2+y^2+z^2}(y+z+1)^2}
   -\frac{2\sqrt{x^2+y^2+z^2}}{(y+z+1)^3},
  \dots\right)\Big|_{P}=(1,-2,-2),$$
故方向导数
$$D_n f(P)=\nabla f(P)\cdot n=(1,-2,-2)\cdot(-1,0,0)=-1.$$
（沿 $P+t n=(1-t,0,0)$，当 $t$ 充分小时
$f(P+t n)=\sqrt{(1-t)^2}=1-t$，其导数为 $-1$，与上式一致。）
-/

/-- 第三题：$P$ 在曲面上，梯度为 $(6,0,0)$，内单位法向量为 $(-1,0,0)$，
且沿该方向的方向导数为 $-1$。 -/
abbrev p3_stmt : Prop :=
  surfaceF3 point3 = 0 ∧
    grad3 point3 = ![6, 0, 0] ∧
      inwardNormal3 = ![-1, 0, 0] ∧
        dirDeriv3 inwardNormal3 = -1

end

end awesome_exams.ma127.final.y2023_fall.p3
