module

public import awesome_exams.ma203a.final.y2022_fall_b.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p6

@[expose] public section

/-!
数学依据说明：
- 利用 $\cos^2(nx) = \frac{1 + \cos(2nx)}{2}$，将积分拆为
  $\frac{1}{2}\int_1^2 \ln x\,dx + \frac{1}{2}\int_1^2 \ln x \cos(2nx)\,dx$。
- 第一项原函数为 $x\ln x - x$，在 $[1,2]$ 上的值为 $\frac{2\ln 2 - 1}{2} = \ln 2 - \frac{1}{2}$。
- 第二项由 Riemann-Lebesgue 引理（对 $\ln x$ 在 $[1,2]$ 上连续可微分部积分一次）随 $n \to \infty$ 趋于 $0$。
-/

/-- 第六题命题：$\displaystyle\lim_{n\to\infty} I(n) = \ln 2 - \frac{1}{2}$。 -/
abbrev p6_stmt : Prop :=
  Filter.Tendsto I Filter.atTop (nhds (Real.log 2 - 1 / 2))

end

end awesome_exams.ma203a.final.y2022_fall_b.p6
