module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p5

@[expose] public section

/-!
# MA127 2024 春 期中 第五题的给定对象

原题面：曲线 $r=1-\cos\theta,\ 0\le\theta\le\pi$ 绕 $x$ 轴旋转形成
旋转面 $S$，求 $S$ 的面积。

极坐标下 $x=r\cos\theta$，$y=r\sin\theta$，弧长微元
$ds=\sqrt{r^2+(r')^2}\,d\theta$，其中 $r'(\theta)=\sin\theta$。
绕 $x$ 轴旋转的曲面面积
$$S=\int_0^\pi 2\pi y\,ds
 =\int_0^\pi 2\pi(1-\cos\theta)\sin\theta
   \sqrt{(1-\cos\theta)^2+\sin^2\theta}\,d\theta.$$
由 $(1-\cos\theta)^2+\sin^2\theta=2-2\cos\theta=4\sin^2(\theta/2)$，
在 $[0,\pi]$ 上平方根为 $2\sin(\theta/2)$，作代换 $u=\theta/2$ 得
$$S=32\pi\int_0^{\pi/2}\sin^4u\cos u\,du=\frac{32\pi}{5}.$$
-/

/-- 第 5 题极坐标曲线 $r(\theta)=1-\cos\theta$。 -/
noncomputable def r5 (θ : ℝ) : ℝ := 1 - Real.cos θ

end

end awesome_exams.ma127.midterm.y2024_spring.p5
