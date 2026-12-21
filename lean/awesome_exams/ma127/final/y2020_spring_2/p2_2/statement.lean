module

public import awesome_exams.ma127.final.y2020_spring_2.p2_2.defs
public import Mathlib.Data.Set.Card

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_2

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）2-2（选择题）

原题面：曲线 $r=\frac12$ 与 $r=\cos 2\theta$ 有多少个交点？
(A) $2$，(B) $4$，(C) $6$，(D) $8$。

计算：在极坐标（允许半径取负）下，两点重合需对玫瑰线上满足
$|r|=\frac12$ 的参数计数：
- $\cos 2\theta=\frac12$ 给出圆周上角度为
  $\frac{\pi}{6},\frac{5\pi}{6},\frac{7\pi}{6},\frac{11\pi}{6}$ 的 $4$ 个点；
- $\cos 2\theta=-\frac12$（$r=-\frac12$，点方向为 $\theta+\pi$）又给出角度为
  $\frac{\pi}{3},\frac{2\pi}{3},\frac{4\pi}{3},\frac{5\pi}{3}$ 的 $4$ 个点。

共 $8$ 个不同交点，正确选项为 (D)。

命题用集合交集基数 `Set.ncard = 8` 表示“交点恰有 $8$ 个”；
`ncard` 对无限集取垃圾值 $0$，故等于 $8$ 同时蕴含交集有限。
-/

/-- 2-2：两极坐标曲线的交点恰有 $8$ 个（选项 (D)）。 -/
abbrev p2_2_stmt : Prop :=
  (polarCircle2 ∩ polarRose2).ncard = 8

end

end awesome_exams.ma127.final.y2020_spring_2.p2_2
