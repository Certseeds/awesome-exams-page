module

public import awesome_exams.ma102a.final.y2023_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p3

open MeasureTheory

@[expose] public section

/-!
# MA102a 2023 春 期末 第 3 题

原题面：计算积分 $\iiint_\Omega z\,dx\,dy\,dz$，$\Omega$ 为 $\mathbb{R}^3$ 中由
球面 $x^2+y^2+z^2=a^2$，$a>0$，和锥面 $z=\sqrt{x^2+y^2}$ 围成的立体。

形式化约定：

- 取通常理解：$\Omega$ 为球内、锥面之上的部分
  $x^2+y^2+z^2\le a^2,\ z\ge\sqrt{x^2+y^2}$，即 `region3 a`。
- `tripleIntegral3 a` 是 `region3 a` 上关于 $\mathbb{R}^3$ 乘积 Lebesgue 测度的
  集合积分 $\int_{p\in\mathrm{region}_3(a)} p_2$（见 `defs.lean`），
  不再把球坐标迭代积分硬编码为定义。
- 命题为对所有 $a>0$，该积分为 $\frac{\pi a^4}{8}$。
-/

/-- 第 3 题：$\iiint_\Omega z\,dx\,dy\,dz=\frac{\pi a^4}{8}$。 -/
abbrev p3_stmt : Prop :=
  ∀ a : ℝ, 0 < a → tripleIntegral3 a = Real.pi * a ^ 4 / 8

end

end awesome_exams.ma102a.final.y2023_spring.p3
