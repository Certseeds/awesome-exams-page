module

public import awesome_exams.ma117.final.y2020_fall.p9.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p9

@[expose] public section

/-!
# MA117 2020 秋 期末 第 9 题（计算题）

原题面：设
$$f(n)=\sum_{m=1}^{n}\int_0^m
\cos\frac{2\pi n\lfloor x+1\rfloor}{m}\,dx,$$
其中 $\lfloor x+1\rfloor$ 是不超过 $x+1$ 的最大整数。求 $f(2021)$。

答案：$f(2021)=2112$。

命题 `p9_stmt` 断言 `f9 2021 = 2112`。推导见 `defs.lean`：
按 $\lfloor x+1\rfloor$ 分段求和得内层为
$\sum_{j=1}^m\cos(2\pi nj/m)$，当且仅当 $m\mid n$ 时等于 $m$，否则为 $0$；
故 $f(n)$ 是 $n$ 的正因数之和。$2021=43\cdot47$，
$f(2021)=1+43+47+2021=2112$。
-/

/-- 第 9 题：$f(2021)=2112$。 -/
abbrev p9_stmt : Prop :=
  f9 2021 = 2112

end

end awesome_exams.ma117.final.y2020_fall.p9
