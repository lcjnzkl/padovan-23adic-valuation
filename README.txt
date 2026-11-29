Padovan 数列在 23 处的估值
========================

请先读 padovan_23adic_revised.pdf（中文修订版，5 页）。
padovan_23adic_valuation.pdf 是保留作对照的原稿，不是当前定稿。
全项目采用 P_0=P_1=P_2=1，P_(n+3)=P_(n+1)+P_n，允许任意整数下标。

后续研究：阶乘分解完全解、Lean 4 形式化与分支判据注记
---------------------------------------------------
DEEP_RESEARCH_extensions.pdf 给出完整证明、Lean 4 可信边界对照与精确计算证书；
DEEP_RESEARCH_extensions.md 是可编辑源稿。
第 1 节（主定理）在所有整数下标上分类任意多个阶乘的乘积：仅取值 1、2、4、12、16，
全部 18 个整数下标与表示见其中表 1。两个参数均至少为 2 时，只有 P_(-18)=P_(-15)=P_6=2!·2!
和 P_10=2!·3!（及交换）。单阶乘的正下标情形早已由 Irmak (2019) 解决，不是新结果。
第 2 节说明 Lean 4 形式化与 Bravo (2023) 式 (3.6) 的边界；
第 3 节（补充注记）区分“全周期均匀”和“每条模 p-1 分支等距”，对后者给出含初值、
退化递推及 p=2,3,5 的充要判据；前者已有 Knight–Webb 和 Tichy–Turnwald 的分类。
    python verify_factorials.py      核实相位界、枚举阶乘乘积并双向检查全部下标
    python phase_certificate.py      单独复核 2^(-384) 外向取整切比雪夫相位证书
    python branch_criterion.py       对照补充注记的有限判据与直接模轨道
后续研究稿与 Lean full_table 调用了已发表的负下标对数线性型下界 Bravo (2023) (3.6)；
完整性不是从有限搜索推测的。

Lean 形式化复核
--------------
lean/README.md 给出定理入口和复现命令。项目已用 Lean 证明 23 处分支等距双射，
以及所有非负下标的阶乘乘积解表。全整数解表只显式引用 Bravo (2023) 式 (3.6)
的负下标下界；这条文献定理本身未形式化。一般三阶递推的分类不在此次 Lean 覆盖内。
在 lean 目录执行 lake build（含公理审计），或 lake env lean Audit.lean 查看依赖。

结论
----
固定 j=0,...,21 中的一个。对任意整数 t,u，
    v23(P_(j+22t) - P_(j+22u)) = v23(t-u)，其中 v23(0)=+∞。
所以对每个 k>=1，模 23^k 的最小周期为 22·23^k。在每个周期内，
任一指定剩余值恰出现 22 次；限制在一条模 22 的分支中则恰出现一次。
这也给出求解 P_n ≡ a (mod 23^k) 的逐位算法，不要求 a=0。

对 a=0，一个模 506 周期内有 22 个零类 r。其上精确公式是
    v23(P_(r+506m)) = 1 + v23(m-μ_r)；
其余类的估值恒为 0。roots.csv 按 r 排序，列出整数零点 z（若有）、
斜率 w、常数项 u，以及 μ_r 模 23、529、12167 的最小非负代表 m1、m2、m3。
例：r=26 时这三个代表是 12、150、2795，不是三个单独的数位。

整数零点恰为 -17、-8、-4、-3、-1：修订版第 4 页列出一份模 59 的有限证书，
再用提升引理排除无限多个其余下标。这五类 μ_r 精确等于 -1；
另十七类的 μ_r 不是整数，但本项目没有判定其是否为有理数。

复算（在本目录运行，Python 3.10+，仅用标准库）
--------------------------------------------
    python verify.py                  检查数值证书、整张发表用表和边界情况
    python padovan.py table           不读取 CSV，重新计算并打印同格式的表
    python padovan.py valuation -17   输出 infinity；负下标按逆递推解释
    python padovan.py valuation 75926 输出 3，而非仅报告“至少为 3”
    python padovan.py solve 4 0 3     在 n=4+22t 分支解 P_n ≡ 0 (mod 23^3)

最后一例返回 t ≡ 3451 (mod 12167)，即 n ≡ 75926 (mod 267674)。
solve 的三个参数是分支 j、目标值 a、精度 k；所有 22 条分支合在一起才是全体解。
计算器用商环快速幂及逐位提升；验证器另用逐项递推完整扫描模 23^2、23^3、
23^4 的零类。最高一层覆盖 6,156,502 项；模 23、23^2、23^3 还检查每条分支的
全部剩余值和首次周期回归。验证不依赖 assert 开关，也不以固定精度冒充精确估值。

和原稿的区别
------------
1. 原稿 §3 的二次因子一次项写错。若 α^3=α+1，正确因子是
   X^2+αX+α^2-1，其判别式的估值由 disc(f)=disc(Q)·f'(α)^2 直接得到。
2. 原稿 §6 从零点附近的结论跳到了全体整数。修订版用有限差分逐层证明等距，
   正负下标同一证明。只看特征多项式也不够：例如 Perrin 初值 (3,0,2)
   使用同一个递推，模 23 通项却是 3^n+2·10^n，步长 22 的差分恒为零。
3. 原表前两列根截断复算无误，但旧脚本没比对第二列、没执行第三位检查。
   原稿示例 26+506·150 应为 75926；-1 模 529 是 528，不是 22。
   估值至少为 4 的位置在每条零类上以 23^3 为 m 的周期，不是 529。
4. 旧脚本以短区间搜索代替全体整数零点分类，还把模 23^25 为零返回为 99。
   新版只对证明为真零的项返回无穷；其余项若精度不足会继续提高精度。

已有工作与可编辑源稿
--------------------
Faisant, On the Padovan sequence, 定理 5.1(4)，已给出周期 506。
其下标比本项目大一：P_n=T_(n+1)。https://arxiv.org/abs/1905.07702
Bravo、Bravo、Luca (2022) 已证明 Padovan 序列的零重数为五：
https://doi.org/10.1007/s00574-022-00315-7
原稿所谓 Tribonacci 猜想“仅在分歧素数失效”不成立；Bilu 等人的定理 1.5
给出无限多个素数的反例：https://arxiv.org/abs/2210.16959
本文不作首创性断言，也不从几位 23 进数位推断无理性。

padovan_23adic_revised.typ 是排版源码，直接读取 roots.csv，没有第二份手抄表。
只有重建 PDF 才需要 Typst 0.15（Windows 默认宋体、微软雅黑）：
    typst compile padovan_23adic_revised.typ
其他平台可用 --input "serif=Noto Serif CJK SC" --input "sans=Noto Sans CJK SC"
指定已安装的中文字体。阅读 PDF 和运行上述 Python 命令不需要 Typst。
后续研究稿 PDF 的重建命令（Pandoc 3.9、Typst 0.15；中间排版文件不必保留）：
    pandoc --fail-if-warnings -f markdown+tex_math_single_backslash -t typst --template=extensions_pdf.typst DEEP_RESEARCH_extensions.md -o extensions_render.typ
    typst compile extensions_render.typ DEEP_RESEARCH_extensions.pdf
