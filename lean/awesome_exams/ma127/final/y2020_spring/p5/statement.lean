module

public import awesome_exams.ma127.final.y2020_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p5

@[expose] public section

/-!
# MA127 2020 春 期末 第 5 题

原题面：求曲线
$\mathbf r(t)=(12\sin t)\mathbf i-(12\cos t)\mathbf j+5t\mathbf k$
上距点 $(0,-12,0)$ 沿曲线距离为 $26\pi$ 的点。

答案：$(0,-12,10\pi)$ 与 $(0,-12,-10\pi)$。

计算：$|\mathbf r'(t)|=\sqrt{(12\cos t)^2+(12\sin t)^2+5^2}=13$，
故从 $t=0$ 沿曲线到参数 $t$ 的弧长为 $13|t|$。令 $13|t|=26\pi$ 得
$t=\pm2\pi$，代回得
$\mathbf r(2\pi)=(0,-12,10\pi)$，
$\mathbf r(-2\pi)=(0,-12,-10\pi)$。

命题断言满足弧长条件的曲线上点集恰为上述两点。
-/

/-- 第 5 题：曲线上与 $(0,-12,0)$ 沿曲线距离为 $26\pi$ 的点恰为
$(0,-12,10\pi)$ 与 $(0,-12,-10\pi)$。 -/
abbrev p5_stmt : Prop :=
  pointSet5 = {pointPlus5, pointMinus5}

end

end awesome_exams.ma127.final.y2020_spring.p5
