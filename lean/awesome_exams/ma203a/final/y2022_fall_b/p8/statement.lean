module

public import awesome_exams.ma203a.final.y2022_fall_b.p8.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p8

@[expose] public section

/-!
数学依据说明：
- 参数法：令 $F(a) = \int_0^{+\infty} e^{-x}\frac{\sin(ax)}{x}dx$（$a \ge 0$），则 $F(0) = 0$，
  且 $F'(a) = \int_0^{+\infty} e^{-x}\cos(ax)dx = \frac{1}{1+a^2}$。
- 因此 $F(1) = F(1) - F(0) = \int_0^1 \frac{da}{1+a^2} = \arctan 1 = \frac{\pi}{4}$。
- 数值核验（`uv run python`，mpmath）：
  $\int_0^{50} e^{-x}\sin x / x\,dx \approx 0.7853981633974483096 \approx \pi/4$。
-/

/-- 第八题命题：反常积分 $\int_0^{+\infty} e^{-x}\frac{\sin x}{x}dx$（以变上限定积分当 $R \to +\infty$ 的极限定义）
收敛于精确值 $\frac{\pi}{4}$。 -/
abbrev p8_stmt : Prop :=
  Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, g x) Filter.atTop (nhds (Real.pi / 4))

end

end awesome_exams.ma203a.final.y2022_fall_b.p8
