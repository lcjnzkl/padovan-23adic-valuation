#let serif = ("Libertinus Serif", sys.inputs.at("serif", default: "SimSun"))
#let sans = sys.inputs.at("sans", default: "Microsoft YaHei")
#let ink = rgb("#192d33")
#let teal = rgb("#17675e")
#let pale = rgb("#eff6f3")
#let rule = rgb("#b9cbc6")
#set document(title: "Padovan 数列在 23 处的估值：从单个零点到全部剩余值", date: none)
#set text(font: serif, lang: "zh", region: "CN", size: 12pt, fill: ink)
#set par(justify: true, leading: 0.78em)
#set page(paper: "a4", margin: (x: 23mm, top: 22mm, bottom: 22mm),
  header: [
    #set text(font: sans, size: 8pt, fill: teal)
    PADOVAN #h(0.6em) / #h(0.6em) 局部数论 #h(1fr) 研究札记 · 修订版
    #v(-4pt)
    #line(length: 100%, stroke: 0.5pt + rule)
  ],
  footer: context [
    #set text(font: sans, size: 8pt)
    #line(length: 100%, stroke: 0.5pt + rule)
    #v(-3pt)
    分歧素数 23 #h(1fr) #counter(page).display() / #counter(page).final().first()
  ])
#show heading: set text(font: sans, fill: ink)
#show heading.where(level: 1): set text(size: 18pt)
#show heading.where(level: 2): set text(size: 14pt, fill: teal)
#let label-text(s) = text(font: sans, size: 8.5pt, fill: teal, weight: "bold", s)
#let result(body) = block(width: 100%, inset: 10pt, fill: pale,
  stroke: (left: 2pt + teal), body)
#let headcell(body) = table.cell(fill: teal, text(fill: white, body))

#label-text[问题与结论]
#v(4pt)
#text(font: sans, size: 23pt, weight: "bold")[Padovan 数列在 23 处的估值]
#v(2pt)
#text(font: sans, size: 14pt, fill: teal)[从单个零点到全部剩余值]

取 $P_0=P_1=P_2=1$，令 $P_(n+3)=P_(n+1)+P_n$。前三项的下标很重要：若改用
$0,1,1$ 开头的版本，所有零点下标都要平移。由 $P_n=P_(n+3)-P_(n+1)$，
数列在整个 $bb(Z)$ 上有唯一定义。记 $v_p$ 为 $p$ 进估值，约定 $v_p(0)=+infinity$。

#result[
  *主定理.* 固定 $0<=j<22$。对任意整数 $t,u$，
  $ v_23(P_(j+22t)-P_(j+22u)) = v_23(t-u). $
  因而对每个 $k>=1$，当 $t$ 走过模 $23^k$ 的一个完全剩余系时，
  $P_(j+22t)$ 也恰好走过一个完全剩余系。这不只给出零点：它同时解出了
  $P_n equiv a (mod 23^k)$ 的每一个目标值 $a$。
]

== 1. 从特征多项式读出模 23 的斜率

$f(X)=X^3-X-1$ 的判别式是 $4-27=-23$，并且在 $bb(F)_23$ 上
$f(X)=(X-3)(X-10)^2$。若 $alpha$ 为简单根 $3$ 的 Hensel 提升，则准确的分解是
$ f(X)=(X-alpha) Q(X), quad Q(X)=X^2+alpha X+alpha^2-1. $
这里 $alpha^2-1=1/alpha$。由判别式的乘积公式，
$op("disc")(f)=op("disc")(Q) f'(alpha)^2$；而 $f'(3) equiv 3 (mod 23)$，
故 $v_23(op("disc")(Q))=1$。这解释了分歧，不需要用高精度近似判定判别式。

在模 23 意义下，三个解 $3^n,10^n,n 10^n$ 满足上述递推。
代入三个初值并向两端递推，得到对所有整数 $n$ 成立的恒等式
$ P_n equiv 4 dot 3^n+(18n-3)10^n (mod 23). $
两个非零底数的 22 次幂都等于 1（模 23）；记 $Delta P_n=P_(n+22)-P_n$，则
$ Delta P_n equiv 18 dot 22 dot 10^n equiv 5 dot 10^n (mod 23). $
这个差在每条分支 $n=j+22t$ 上都是同一个非零值 $beta_j=5 dot 10^j$
（模 23）。下面证明：它还控制着以后的每一位。

#pagebreak()
#label-text[证明]
= 为什么斜率在提升时不变

记 $p=23$，$V_n=(P_(n+2),P_(n+1),P_n)^top$，$e=(0,0,1)$。
写 $V_(n+1)=M V_n$，令 $E=M^22-I$。直接乘法给出
$ M=mat(0,1,1;1,0,0;0,1,0), quad
  E equiv D=mat(15,12,13;13,15,22;22,13,16) (mod p). $
$det M=1$，所以负矩阵幂也有意义。由 $D^2 equiv 0 (mod p)$ 得
$(I+E)^h equiv I+h E (mod p)$（$h in bb(Z)$）。在 $(I+E)^p$ 的展开中，
对 $2<=i<=p-1$，二项式系数和 $E^i$ 均被 $p$ 整除
（矩阵整除均指逐项整除）；最后的 $E^23$ 被 $p^11$ 整除。因此
$ M^(22p) equiv I+p E (mod p^2). $

== 2. 一个只用整数幂的提升引理

设 $q$ 是奇素数，$A=I+q B$。对任意 $ell>=0$ 及 $h in bb(Z)$，有
$ A^(q^ell h) equiv I+q^(ell+1) h B (mod q^(ell+2)). $
事实上，对 $d>=1$ 展开 $(I+q^d C)^q$，一次项是 $q^(d+1) C$；
中间各项被 $q^(1+2d)$ 整除，末项被 $q^(q d)$ 整除，两者都至少含
$d+2$ 个 $q$。归纳后再取 $h$ 次幂即得。负幂用
$(I+q^d C)^(-1) equiv I-q^d C (mod q^(d+1))$，在模素数幂的可逆矩阵群内计算即可。

== 3. 有限差分、最小周期与频数

取 $n=j+22t$。若 $s>=1$，对 $A=M^(22p)$ 应用引理，取 $ell=s-1$；
因 $(A-I)/p equiv E (mod p)$，再左乘 $e$、右乘 $V_n$ 得
$ P_(n+22p^s h)-P_n equiv p^s h beta_j (mod p^(s+1)). $
这里用了 $e E V_n=Delta P_n$。当 $s=0$，同式由 $(I+E)^h equiv I+h E$
直接得到。给定非零差 $t-u=p^s h$，$p$ 不整除 $h beta_j$，所以左右差的
估值恰是 $s$；两参数相等时两边均为无穷。这就证明了主定理。

等估值意味着模 $p^k$ 的分支映射既良定义又单射；有限集等大，所以满射。
因此 $22p^k$ 是整个数列的周期。若 $L$ 是任一正周期，则它也是模 $p$
的差分 $5 dot 10^n$ 的周期。因 $10^2 equiv 8$、$10^11 equiv -1 (mod p)$，
10 的阶为 22，故 $L=22h$。主定理给出 $p^k divides h$；
于是 *最小周期恰为* $22p^k$。每个目标值每周期恰出现 22 次，每分支一次。
特别地，$v_23(P_n)>=k$ 的自然密度为 $23^(-k)$（$k>=1$），而
$v_23(P_n)=k$ 的密度为 $22/23^(k+1)$（$k>=0$）。

#pagebreak()
#label-text[估值与计算]
= 从 22 条分支还原零点公式

令 $F_j(t)=P_(j+22t)$。上一页得到的模 $p^k$ 置换在降模时相容，
所以取逆极限得到 $F_j:bb(Z)_23 -> bb(Z)_23$ 的等距双射。
具体地，对任意 $a in bb(Z)_23$，各层唯一解 $t_k$ 满足
$t_(k+1) equiv t_k (mod p^k)$，确定唯一的 $tau_j(a)$。在每一层比较同余就有
$ v_23(P_(j+22t)-a)=v_23(t-tau_j(a)) quad (t in bb(Z)). $
这一步给的是整条分支上的结论，不是把零点邻域内的因式分解推广到全域。

== 4. 模 506 的坐标

现在取 $a=0$。设 $b_j$ 是 $tau_j(0)$ 模 23 的最小非负代表，
$r=j+22b_j$。由于每个分支恰有一个这样的 $r$，它们正好是 $[0,506)$
内的全部 22 个零类。也可直接算出 $r$：用模 23 通项除以 $10^r$，
得 $r equiv (3-4(-2)^j)/18 (mod 23)$，再与 $r equiv j (mod 22)$ 联立。
定义 $mu_r=(tau_j(0)-b_j)/23$；在原来的坐标中得到
#result[
  若 $n=r+506m$ 属于零类，则 $v_23(P_n)=1+v_23(m-mu_r)$，对所有
  $m in bb(Z)$ 成立。其他类一律为 0。这里的每个 $mu_r in bb(Z)_23$ 唯一。
]
记 $u_r=P_r/23 mod 23$，$w_r=(P_(r+506)-P_r)/23 mod 23=beta_j$。
有限差分式在 $s=1$ 给出 $mu_r equiv -u_r/w_r (mod 23)$；
无需事先假设 $u_r$ 可逆，可逆的是 $w_r$。

== 5. 如何解任意目标值，而不枚举整个周期

初始设 $t=0$，当前精度 $p^s=1$。已知 $P_(j+22t) equiv a (mod p^s)$，
求出模 $p^(s+1)$ 的误差后，唯一的下一位为
$ d equiv ((a-P_(j+22t))/p^s) beta_j^(-1) (mod p), quad 0<=d<p. $
用 $t+d p^s$ 替换 $t$ 并提高一位精度。其正确性正是上一页的有限差分式。
求零时提升到模 $23^(k+1)$，所得最小非负代表 $t$ 除以 23 的整数商就是 $mu_r mod 23^k$。
计算 $P_n$ 只需在 $X^3=X+1$ 的商环中对 $X^n$ 作二进制幂运算，
然后将三个系数相加；负下标用 $X^(-1)=X^2-1$。

*例.* 在 $r=26$ 上，$w_r=21$、$u_r=1$。根的前三个截断为
12、150、2795，即 $2795=12+6 dot 23+5 dot 23^2$。
因此 $v_23(P_26)=1$，$v_23(P_6098)=2$，$v_23(P_75926)=3$。
最后一个下标是 $26+506 dot 150$；第三位不匹配，故估值恰为 3，而非仅有下界。

#pagebreak()
#label-text[整数零点]
= 为什么五个就是全部

向后递推 17 步可核实 $P_z=0$，其中
$ Z= { -17, -8, -4, -3, -1 }. $
有限搜索不能排除更远的负下标。模 23 也不适合做这件事：它留下 22 条分支，
而我们只有五个已知整数零点。换用辅助素数 *59*，五个点恰好分开。

== 6. 可复算的模 59 证书

计算 $M^58$ 至模 $59^2$，得 $M^58=I+59 B$，其中
$ B equiv mat(35,27,40;40,35,46;46,40,48) (mod 59). $
所以 58 是模 59 的一个周期，无需预设它是最小周期。从 $(1,1,1)$ 起，
做 58 步 $(a,b,c) |-> (b+c,a,b)$，在每步更新前读取第三坐标：
它为 0（模 59）的下标正好是下表第二行。第三行是
$e B V_z equiv P_(z+58)/59 (mod 59)$，均非零。

#align(center, table(columns: 6, align: (left, center, center, center, center, center),
  inset: (x: 9pt, y: 4pt), stroke: 0.4pt + rule,
  headcell[$z$], headcell[$-17$], headcell[$-8$], headcell[$-4$], headcell[$-3$], headcell[$-1$],
  [$z mod 58$], [41], [50], [54], [55], [57],
  [$e B V_z mod 59$], [5], [53], [46], [40], [27]))

若 $n=z+58h$，$h!=0$，在提升引理中取 $q=59$，$ell=v_59(h)$，
对 $M^58$ 使用该式，得到
$ v_59(P_(z+58h))=1+v_59(h). $
理由是 $P_z=0$，取第三坐标后，最低位系数为 $(h/59^ell)e B V_z$，是单位。
不在这五个模 58 剩余类的项连 59 都不整除。故对所有整数 $n$，
$P_n=0$ *当且仅当* $n in Z$。

回到 23：上述五个 $z$ 均满足 $r=z+506$，于是 $mu_r=-1$ *精确成立*。
其他十七个 $mu_r$ 若是普通整数，则 $r+506mu_r$ 会给出第六个整数零点，
矛盾。这证明它们不是整数；*没有证明*它们不是有理数。

== 文献与范围

Alain Faisant，#link("https://arxiv.org/abs/1905.07702")[*On the Padovan sequence*]
（2019），定理 5.1(4) 已给出模 23 的周期 506；其记号满足 $P_n=T_(n+1)$。
E. F. Bravo、J. J. Bravo、F. Luca，#link("https://doi.org/10.1007/s00574-022-00315-7")[
*On the Multiplicities of Padovan-Type Sequences*]（2022）已给出 Padovan
序列零重数为五的结果。这里给出可独立复算的局部证明，不主张发表优先权；
也不把本序列的单位斜率当成所有三阶递推的性质。

#pagebreak()
#label-text[数据与复核]
= 全部 22 条零类

表中 $m_i$ 是 $mu_r$ 模 $23^i$ 的最小非负代表，*不是*单个数位。
$z$ 为该类中的整数零点，横线表示无整数零点。

#let rows = csv("roots.csv", row-type: dictionary)
#align(center, table(
  columns: (1fr, 1fr, 1fr, 1fr, 1.25fr, 1.35fr, 1.5fr),
  align: center, inset: (x: 3pt, y: 4.5pt), stroke: none,
  fill: (x, y) => if y > 17 { pale } else if calc.odd(y) { rgb("#f4f5f4") },
  table.header(..($r$, $z$, $w_r$, $u_r$, [$m_1$ (mod 23)], [$m_2$ (mod 529)], [$m_3$ (mod 12167)])
    .map(headcell)),
  ..rows.map(row => (row.r, if row.z == "" [—] else [#row.z], row.w, row.u,
                     row.m1, row.m2, row.m3)).flatten()
))

*复核口径.* 表由同目录的 `roots.csv` 直接排版。`padovan.py table` 不读取此表，
用逐位提升重算。`verify.py` 另用逐项加法，分别扫描模 $23^2,23^3,23^4$
的完整周期，把出现零的全部下标与 $r+506m_i$ 逐项比对；最高一层为
$22 dot 23^4=6156502$ 项，覆盖全部 22 行而非抽样。脚本也独立核对前
三层全部剩余值的分支置换以及模 59 证书。任意精度的结论由证明保证，不靠外推。
