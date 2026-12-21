module

public import awesome_exams.ma127.final.y2019_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p8

@[expose] public section

/-!
# MA127 2019 春 期末 第 8 题

原题面：第一卦限中的一个立体由平面 $y=0$、$z=0$ 与曲面
$z=4-x^2$、$x=y^2$ 围成。其密度函数为 $\delta(x,y,z)=xy$，
求该立体的质心。

独立计算（与参考答案一致）：
$$D=\{0\le x\le2,\ 0\le y\le\sqrt x,\ 0\le z\le4-x^2\}.$$
$$M=\int_0^2\int_0^{\sqrt x}\int_0^{4-x^2}xy\,dz\,dy\,dx=\frac{32}{15},$$
$$M_{yz}=\int_0^2 x^2\cdot\frac{x}{2}(4-x^2)\,dx=\frac83,$$
$$M_{xz}=\int_0^2 x\cdot\frac{x^{3/2}}3(4-x^2)\,dx
  =\frac{256\sqrt2}{231},$$
$$M_{xy}=\int_0^2 x\cdot\frac{x}{2}\cdot\frac{(4-x^2)^2}{2}\,dx
  =\frac{256}{105}.$$
故
$$\bar x=\frac{M_{yz}}M=\frac54,\qquad
  \bar y=\frac{M_{xz}}M=\frac{40\sqrt2}{77},\qquad
  \bar z=\frac{M_{xy}}M=\frac87.$$

形式化约定：
- 区域、密度、质量、力矩与质心坐标定义在 `defs.lean` 中，
  积分是区域 `region8` 上关于三维 Lebesgue 体积测度的集合积分；
- 命题断言质心三个坐标为上述精确值。
-/

/-- 第 8 题：立体质心为
$\left(\dfrac54,\dfrac{40\sqrt2}{77},\dfrac87\right)$。 -/
abbrev p8_stmt : Prop :=
  centerX8 = (5 : ℝ) / 4 ∧
  centerY8 = 40 * Real.sqrt 2 / 77 ∧
  centerZ8 = (8 : ℝ) / 7

end

end awesome_exams.ma127.final.y2019_spring.p8
