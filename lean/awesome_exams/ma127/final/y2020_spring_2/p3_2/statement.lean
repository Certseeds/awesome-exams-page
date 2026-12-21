module

public import awesome_exams.ma127.final.y2020_spring_2.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_2

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-2（填空题）

原题面：设 $z=\ln\sqrt{x^{2}+y^{2}}+\tan^{-1}\frac{x+y}{x-y}$，
则 $dz=$ ____。

计算：
$$z_x=\frac{x-y}{x^2+y^2},\qquad z_y=\frac{x+y}{x^2+y^2},$$
故
$$dz=\frac{(x-y)\,dx+(x+y)\,dy}{x^2+y^2}.$$

本命题在定义域 $x\ne y,\ x^2+y^2\ne0$ 上断言上述全微分表达式对
任意 $(dx,dy)$ 成立。
-/

/-- 3-2：全微分 $dz=\dfrac{(x-y)\,dx+(x+y)\,dy}{x^2+y^2}$。 -/
abbrev p3_2_stmt : Prop :=
  ∀ x y : ℝ, x ≠ y → x ^ 2 + y ^ 2 ≠ 0 →
    ∀ dx dy : ℝ,
      dz3_2 x y dx dy =
        ((x - y) * dx + (x + y) * dy) / (x ^ 2 + y ^ 2)

end

end awesome_exams.ma127.final.y2020_spring_2.p3_2
