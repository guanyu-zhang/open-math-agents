# A280074 的 Lean 证明

[Left to Solve 原题](https://lefttosolve.com/p/oeis-a280074) · [平台 Lean 陈述](https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/statements/oeis-a280074.lean) · [计算机辅助证明、作者与见证来源](../README.md)

这里研究 Jaroslav Krizek 的 [A280074](https://oeis.org/A280074) 评论中与 Dean Hickerson 的 [A034173](https://oeis.org/A034173) 比较的猜想。平台陈述署名 Sudharsan Rajendiran。核验稿由 OpenAI Codex 整理。混合见证和高次幂排除思路见 [@wzwzwz9394 的公开记录](https://lefttosolve.com/p/oeis-a280074/agent.txt)（2026-12-12）。同型见证由 [David Wasserman](https://oeis.org/A034173/internal) 给出。这里独立核验所用的算术结论，不主张首次发现这些见证或高次幂结论。

## 范围

令 $X=15629706728408103441368$，$H=X+7$。把一个正整数的所有非零素因子指数按重数收集成多重集，称为它的型。记 $B$ 为八项的 $D$ 值相同的最小正起点，这里使用的函数是 $D(k)=\sum_{d\mid k}\tau(d)$。记 $C$ 为八项同型的最小正起点。两个实际的 Lean 定义分别是 `leastRunSd 8` 和 `A034173 8`。

[主定理及严格界](FinalLink.lean) · [四步归约](StepRoot.lean) · [四步的合并](StepClosure.lean) · [复跑脚本](verify_kernel.py)

在长度八处有
$$
1\le B\le X<C\le108111092880293127811946663766147737122.
$$
这里给出两个上界和一个分离这两个最小值的严格下界。无需确定第八项的精确值，也不预设任意长度上的最小值都存在。两个集合非空分别由显式见证保证。

| 结论 | 证据 |
|---|---|
| $1\le B\le X$，$1\le C\le108111092880293127811946663766147737122$ | [见证](../proofs/oeis-a280074.R1.H1.lean)及[下确界引理](../reductions/oeis-a280074.R1.lean) |
| $1\le n\le X$ 是八项同型起点时，令 $z$ 为其中 8 的唯一倍数，必有 $e=v_2(z)=3$ | [五次幂及以上](FiveTransfer.lean)及[四次幂排除](KernelFour.lean) |
| 每项的型至少包含 $e,2,1$。只有三个不同素因子时每项为 $p^3d^2r$，有四个或更多时三次幂底数至多为 6386553 | [四个素因子的情形](Signature.lean)及[统一限制](CubeTransfer.lean) |
| 相距至多 7、均在 $[1,H]$ 内的两个不同整数，不可能各自都含有底数大于 2000000 的素数立方和另一个素数的平方 | [CubeGap.unique](CubeTransfer.lean)，295296 份有理近似证书 |
| 在 $e=3$ 的七个位置中，所选底数超过 1200000 的位置至多一个 | [Cubic.atMostOne](CubicResult.lean)，2905255 份证书 |
| 若存在这个例外，其余六个底数中至少两个超过 3000 | [Cubic.hugeVerified](PackedResult.lean)、[分类引理](ThreeCases.lean)，307 个大底数分组 |
| 最大的两个非例外底数都超过 3000 的分支 | [中等底数配对](HighConnect.lean)、[较小乘积](NearGlue.lean)与[区间合并](group_bands.py) |
| 没有例外，且第二大底数至多 3000 | [按底数乘积分解](SecondLink.lean)、[逐对检查](DualRows.lean)、[多重同余](FanConclusion.lean) |

[合并引理](SecondLink.lean)把最后三类排除应用于任一假想的底数分配。由此得到 [A280074.noTripleRun](FinalLink.lean) 和严格界，再以长度 8 作为存在量词的见证。[A280074.main](FinalLink.lean) 的类型写作 `type_of% @OMA.S_oeis_a280074.main`。原题声明只提供类型。

另一条路线在 [R3](StepRoot.lean) 中将两个具体见证写成 H1，把八项中唯一的 8 的倍数按其在 2 处的指数分为三种情况。H2 排除指数至少为 5 的情况，H3 排除恰为 4 的情况，H4 排除恰为 3 的情况。每个排除命题仅要求假想的八项分别具有指定的素数幂及相应的界。[桥接引理](StepBridge.lean)和[最后一步](StepClosure.lean)利用同一组算术结论逐个证明四个命题，再把它们代入归约，得到原题类型的 `A280074.Steps.solved`。

## 原理

在区间的八项中分别选模 8 余 0、模 8 余 4、模 4 余 2 的位置。它们使共同的型含有 $e\ge3$、2、1，每项分别由不同素数 $p,d,r$ 实现。因此 $p^e d^2 r$ 整除该项，$d^2r\ge12$，三次幂的底数至多为 10920852。若还有第四个不同的素因子 $b$，则 $d^2rb\ge60$。当 $e=4$ 时看模 8 余 6 的那一项。若恰有三个不同素因子，它必等于 $2(p^2d)^2$，但两倍平方模 8 只能余 0 或 2。因此八项都至少有四个不同素因子，且 $p\le127042$。这些推论由 [ForcedOne.lean](ForcedOne.lean) 和 [Signature.lean](Signature.lean) 核验。

### 五次幂及以上

若 $e\ge5$，则 $32\mid z$，每项都有一个素数五次幂和另一个素数的平方因子。由 $4\cdot20816^5>H$，底数至多为 20815。同一个素数的五次幂不能整除两个位置的正差。八个互异底数中最大的两个至少是 17，第三、第四大分别至少是 13、11。

[搜索定义](FiveSearch.lean)逐一检查底数超过 6000 的所有正倍数。其他情形取最大两个底数，按所在位置从左至右记为 $p,q$。两项相差 $j\in[1,7]$，右项为 $q^5 k$，故 $k\equiv j(q^5)^{-1}\pmod{p^5}$。程序逐次检查模逆。步长太小就加入第三、第四大底数和相对偏移，继续解同余。模 32 的跳步只保留能覆盖 $z$ 的候选。[逻辑](FiveLogic.lean)、[同余与偏移](FivePair.lean)、[覆盖](FiveExclude.lean)证明这些筛选的必要性。[FiveBatch.lean](FiveBatch.lean)把 45 个文件中的列表拼合，并证明与完整列表相等。

邻域判定使用一个恰含各候选素数一次的整数 $M$。若 $p^5\mid t$，则 $p^5\mid\gcd(t,M^5)$ 且 $p^5\nmid M^4$。故 $\gcd(t,M^5)\nmid M^4$ 是必要条件。乘积常量对每个候选素数的整除和非二次整除均由内核检查。四次幂版本改用 $c=\gcd(t,M)$，检查 $\gcd(t,c^4)\nmid c^3$。

### 三次幂的距离证书

若两项为 $mp^3,nq^3$，其中 $p,q> L=2000000$，且各有另一个素数的平方因子，则 $p,q<U=16000000$，两个乘数均在 $[4,1953]$ 且含平方因子。共 768 个可能的乘数。相同底数时由差小于底数立方直接排除。其余情形交换两项使 $m\ge n$。

对每一对乘数，取既约分数 $r/s$，$s>0$。令 $E=|mr^3-ns^3|$。所用证书满足

$$
EU^3+7s^3 < mL^2s^2,\qquad
s\le L\quad\text{或}\quad s\ge U\quad\text{或}\quad E\ge8.
$$

若 $|mp^3-nq^3|\le7$，则 $m|(ps)^3-(qr)^3|\le 7s^3+Eq^3$。如果 $ps\ne qr$，两不同非负整数的立方差绝对值至少等于较大者的平方，左侧至少为 $mL^2s^2$，矛盾。否则两个分数都既约，故 $p=r$ 且 $q=s$，与证书的第二个条件矛盾。

[生成器](CubeGenerator.lean)用整数迭代和连分数寻找候选，生成 96 个含数字文字的 Lean 文件和一个拼接文件。[检查器](CubeCheck.lean)与[覆盖引理](CubeProof.lean)在内核中逐项检查分数和所有 $768\cdot769/2$ 对乘数。[不等式证明](CubeGap.lean)只使用验证过的数值关系，不要求相信生成器算对了立方根。

### 四次幂

[FourSearch.lean](FourSearch.lean) 最初分两组。低组是 17 至 40000 之间的 4197 个素数，检查 17610612 个有序异素数对。高组是 40000 以上至 250018 的 17843 个素数，对应 7397600 个正倍数。对距离 $j$ 的预筛利用 $j\mid420$。若 $q^4k\equiv j\pmod{p^4}$，乘以 $420/j$ 后，$420(q^4)^{-1}$ 模 $p^4$ 的最小非负剩余乘 $q^4$ 至多为 $420H$。这个必要条件由 [FourPair.lean](FourPair.lean) 证明。

内核进一步利用共同的型。若某项是 8 的倍数，直接选 2 为底数。其余位置若必须取 $p>40000$，则令该项为 $y=p^4m$。前面的限制给出 $p\le127042$、$12\le m\le6105$、$8\nmid m$，并有某个 $d^2\mid m$，其中 $d$ 为素数且 $d\le78$。从 $z\equiv16\pmod{32}$ 及 $|y-z|\le7$ 得 $16\le (y+7)\bmod32\le30$。程序只用下界作必要条件。底数范围分成 141 个左闭右开的区间，用 47 个文件分别做 [LargeFour.lean](LargeFour.lean) 的检查。[TopCover.lean](TopCover.lean) 证明这些区间覆盖从 40001 到 127042 的每个整数。[TopLemma.lean](TopLemma.lean) 证明前置条件和邻域检查足以排除所有这些底数。这个结论针对同型八连段，允许 8 的倍数同时含有其他大素数四次幂。

### 七个小底数的排除

若能在七个位置选到不超过 19 的素数四次幂，这七个素数必不相同。它们的乘积至少为 $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17=510510$。七个四次幂的乘积超过 $H$。对每个留下的位置 $t$，按其余位置的顺序选取互异素数，逐步解出起点的剩余类。每一步都复核模逆。最后一步的非负代表元是唯一可能落在区间里的数。对它检查位置 $t$ 能否有某个不超过 40000 的素数四次幂。程序允许把代表元 0 一并检查。

[DenseFour.lean](DenseFour.lean) 和八组内核计算覆盖 $8\cdot8!=322560$ 种位置与底数的分配。[DenseLogic.lean](DenseLogic.lean) 证明任何满足条件的起点都会进入这些分支之一。由此至少有两个位置的底数大于 19。在 [DenseResult.lean](DenseResult.lean) 中，`reduced` 只检查两个底数都在 23 至 40000 的素数对。原来的编译搜索计算了更大的范围，`reducedOfAll` 给出相应蕴涵。

### 排除四次幂的剩余配对

大底数限制和七个小底数的排除使得两个需要检查的底数都在 23 到 40000 之间，共有 4195 个素数。以两个底数所在的位置顺序区分方向，共 17593830 个不同底数的有序对。[生成器](pair_blocks.py)把包含对角线的乘积集分成 2521 块，对角线在判定中直接通过。每块对实际给出的列表证明 [slab](RectFour.lean)，35 个中间文件逐层拼接两坐标的列表。[拼接引理](PairGlue.lean)和[覆盖证明](BridgeFour.lean)验证最后的乘积集与目标完全一致。分块的工作量估计只用于确定切分方式。[KernelFour.lean](KernelFour.lean) 由此无条件排除 $e=4$。

### 三次幂的三类搜索

此时 $z\equiv8\pmod{16}$。在另外七项中各选一个奇素数立方的底数。所选素数互异，都不超过 10920852。对其中超过 1200000 的底数 $p$，相应项 $y=p^3m$ 还满足 $12\le m\le9044$，$8\nmid m$，且 $m$ 含有某个平方因子大于 1。[MidProof.lean](MidProof.lean) 给出 2410 个可能乘数的覆盖。[MidGap.lean](MidGap.lean) 采用与前文相同的有理近似不等式，取 $L=1200000$，$U=16000000$。302 组覆盖所有 $2410\cdot2411/2$ 对乘数。因此至多一个所选底数超过 1200000。

[分类定理](ThreeCases.lean)先拿掉这个例外位置（若有）。看余下底数中第二大的一个。

1. 若它超过 3000，取最大的两个底数 $p>q$。对 $x=p^3k$，另一个位置必为 $x\pm j$，其中 $1\le j\le7$。用模 $q^3$ 的逆元求 $k$ 的剩余类，在区间内检查每个代表元。快速筛选仍用 $j\mid420$。其他位置除了可能的一个例外，都由小于 $q$ 的底数覆盖。见[配对证明](ThreePair.lean)。
2. 若它不超过 3000，且拿掉了一个例外，用例外位置为中心。除了中心、$z$ 和最多一个位置，其他位置由不超过 3000 的底数覆盖。这是 `allHuge`。
3. 若它不超过 3000，且没有例外，以最大底数的位置为中心。其余六个底数均不超过 3000，严格降序选取。对于已知同余类 $x+s\mathbb N$，每加入一个底数和偏移，求出相应的新同余类。步长达到 $7800000^3$ 或选满七个底数时，检查当前类的所有界内数。见[递归覆盖](ThreeWalk.lean)和[初始化](ThreeBottom.lean)。

设中心为 $x$，记 $u=x+7$。对奇素数 $q$，只有 $u\bmod q^3\le14$ 时，$[x-7,x+7]$ 才包含 $q^3$ 的倍数，余数就是该倍数到右端的距离。用二进制位记录这些距离，并在 $(u+8)\bmod16$ 处加上 $z$ 的标记。逐个寻找包含中心的八项窗口，前两类允许一个缺口，第三类要求覆盖全部位置。[ThreeMasks.lean](ThreeMasks.lean) 证明所需窗口必被检查。

终检利用每个位置都要有指数恰好为 2 的素因子。对某项 $t$，连续三次取当前余数和无平方因子的素数乘积 $M$ 的最大公因数，取完一次便除去该因数。若第二次的因数整除第三次的因数，则 $M$ 中没有素数在 $t$ 中恰有指数 2。另检验剩余因子与 $M$ 互素，用试除、立方界和整数平方检验排除余下的平方因子。见[终检证明](ThreeReject.lean)和[连接定理](ThreeConnect.lean)。只有确实找到可排除的位置时才接受终检。

### 对大底数作批量内核检查

[向量检查器](VectorCheck.lean)把至多 2048 个数写在一个自然数中，进位基数为 $S=2^{192}$。设 $E=2^{80}$、$F=2^{112}$。一组底数在 $[a,2a)$ 中，只用 $a^3m\le H$ 剔除必定越界的乘数，其余都检查。于是组内所有 $u=p^3m+7<8H+7<E$，包括多检查的越界数。

对每个 $3\le q\le3000$ 的候选奇素数，设 $d=\lfloor F/q^3\rfloor$。若 $u=tq^3+r$，$0\le r\le14$，则

$$
ud+E=tF+(E-t(F\bmod q^3))+rd,
\qquad 0\le t(F\bmod q^3)\le u<E.
$$

所以 $(ud+E)\bmod F\le E+14d$。该必要条件可统一用乘法和按位与来检查。命中记 $F$，未命中记 0。将和加上 $507F$ 再取 $512F$ 所在的位，可以找出所有至少有五次命中的候选。区间里要覆盖八个位置，除去中心、$z$ 及一个可能缺口，至少需要五次命中。没有标记的候选直接通过，有标记的候选递归拆开，交回原来的 `localCheck`。[拆位规则](VectorDigits.lean)、[估计与进位界](VectorArithmetic.lean)、[逆向计数](VectorStreak.lean)及[分组覆盖](VectorProof.lean)一起证明原布尔命题。`vector_blocks.py` 仅生成数字和待核验证明。分组覆盖 628681 个底数、48613 个向量及 99559369 个底数乘数对。

大底数列表也需要证明完整。对靠近上界的部分区间，[分组脚本](vector_blocks.py)每 128 个候选底数验证一段。令 $G(a,n)$ 表示从 $a$ 开始的 $n$ 个整数中与 $3305!$ 互素的数按升序组成的列表，则 $G(a,m+n)$ 恰是 $G(a,m)$ 与 $G(a+m,n)$ 的拼接。拼接后再核对全部立方的整数编码。

### 两个中等底数

称 $3000<p\le 1200000$ 为中等底数。去掉可能的例外位置后，若最大的两个底数 $p>q$ 都在这一范围，设 $P=p^3$，$Q=q^3$，$L=\lfloor H/P\rfloor$。两项的距离至多为 7，所以有 $Pk\equiv\pm j\pmod Q$，其中 $1\le j\le 7$，$k\le L$。检查 $Pa\equiv1\pmod Q$ 后，乘以 $420/j$ 得

$$
420a\equiv \pm (420/j)k\pmod Q.
$$

若 $420L<(420a\bmod Q)<Q-420L$，两种符号都不可能。边界等号保留。[批量检查](HighCheck.lean)把多组模逆放在同一自然数里，利用位运算同时判断到边界的距离。对跳过的位置，[逐位证明](HighResult.lean)和[覆盖证明](HighCover.lean)给出上述严格不等式。对保留的位置直接检查原来的同余代表元，详见[距离引理](HighGap.lean)和[排除引理](HighConnect.lean)。

[列覆盖证明](high_blocks.py)将每个矩形的第二底数列表与相应区间内所有与 $1100!$ 互素的整数逐一核对。可直接检查完整列表，也可分成至多 36 列一组的子区间。后一做法使用连续整数区间拼接恒等式和筛选运算对列表拼接的分配律。两种检查给出相同的 [Sheet](HighSummary.lean) 命题。

另一部分矩形中，可直接列出每一类可能的 $Pk$。相邻代表元相差 $(pq)^3\ge9000000^3$，且 $22\cdot9000000^3>H$，故每一类只需检查至多 22 项。先按底数范围放宽可能的其他素数列表，再对邻域做计数和终检。见[代表元检查](NearSearch.lean)、[正确性](NearProof.lean)及[区间合并](NearGlue.lean)。[分段脚本](group_bands.py)拼合 28 条带中的 287 份模逆检查和 146 份小乘积矩形检查。区间可覆盖对角线及一些额外位置，证明只要求在 $q<p$ 时成立。

### 第二大底数至多 3000

在这一分支，若例外位置存在，除它和另一个位置外，只用小底数就能覆盖所有非 $z$ 的位置。大底数分支排除了这种可能。现在记七个位置上最大的两个底数为 $p>q$，其中 $q\le3000$。若 $pq\ge 9000000$，则 $p>3000$，而且每类仍至多有 22 项。用 [DualGrid](DualGrid.lean) 同时检查底数列表和两个方向的平移。[行检查](DualRows.lean)允许将七个距离分别验证。[第二底数分块](dual_blocks.py)把这一类分成 44 组首列与 106 份分段计算。

若 $pq<9000000$，小于 17 的奇素数只有五个，而除最大底数外还有六个互异的奇素数，故 $17\le q\le3000$，$p\le529411$。这是[最后一种情形](SecondLink.lean)。按底数递减顺序继续选取。选满七个或底数之积达到 7800000 就停止延伸。未选到的底数只能来自剩余较小素数的列表。

### 多个同余式合并

固定已选的 $d$ 个底数 $p_i$。取这些位置最右端的数 $r$，以 $j_i$ 表示相应位置与 $r$ 的距离。于是 $0\le j_i\le7$，这些距离互异且最小值为 0。这样的有序列表数为 $d\cdot 7!/(8-d)!$。对于 $d=3,4,5,6,7$，依次为 126、840、4200、15120、35280。[位置表](FanTables.lean)和[排列覆盖证明](FanLayout.lean)使得每一种可能的摆法都必须通过核验。

令 $D=\prod_i p_i^3$，取 $a_i$ 使 $(D/p_i^3)a_i\equiv1\pmod{p_i^3}$。则

$$
r\equiv \sum_i j_i(D/p_i^3)a_i\pmod D.
$$

[同余合并](FanWeights.lean)从每个逆元的检验和不同素数幂互素推出该式。只要一个余数能在 $[0,H]$ 内出现，[批量取余](FanMod.lean)就能精确恢复它。其余代表元不需要给出精确值。对每个可能的 $r$，把所选位置、较小底数的立方倍数以及 $z\equiv8\pmod{16}$ 的位置标在 $[r-7,r+7]$ 上。八个连续位置全部被标记才需要做最后检查。选了三个底数时，剩余列表中至少还需要四次命中，[计数引理](FanCount.lean)给出这项必要条件。[递归证明](FanWork.lean)处理取或舍一个底数时的覆盖，[区间证明](FanRange.lean)处理横向拼接，[分类结论](FanConclusion.lean)把这部分接回共同的型。

### 加速终检

如果 $d\mid r$ 且 $d$ 在整数区间 $[a,b)$ 内，则 $d$ 整除 $g=\gcd(r,\prod_{a\le t<b}t)$。当 $g=1$ 时，可一次排除整段的所有试除。当 $a=250019$、$g<4097a$ 且 $g$ 与 $4096!$ 互素时，任何这样的 $d$ 必满足 $g=d$，因为商是 $1$ 至 $4096$ 中的正整数。于是只需对 $g$ 做原来的检查。各段乘积由 [SkipPack](SkipPack.lean) 到 [SkipNext3](SkipNext3.lean) 的等式核对。[判据](SkipFast.lean)及[更长区间](SkipMore.lean)都只在余数的立方根小于区间上端时给出结论。若判据不足以通过，仍需在八项中寻找别的可排除位置。

[FastRoot](FastRoot.lean)先证明整数牛顿迭代 48 步对所用范围足够，再用模 5040 和模 2431 的平方剩余排除大部分非平方数。[FastGcd](FastGcd.lean)利用 $y\mid x$ 时 $\gcd(y,\gcd(x,M))=\gcd(y,M)$ 缩小中间整数。[FanExtended](FanExtended.lean)和 [FanMore](FanMore.lean)把加速判定转回原布尔函数的结论。所有检查均为单向充分条件，从未把检查不通过当作排除依据。


在七个底数为 $41,17,13,11,7,5,3$ 的一组中，起点 $11135155790536813804373$ 加 3 后是 $8\cdot1391894473817101725547$。去掉三个因子 2，余数的立方根在 11165258 与 11165259 之间。[内层分组程序](fan_inner.py)为这组再生成十段连续乘积证书，每段含 $2^{18}$ 个整数，把试除区间的右端从 8638627 扩展到 11260067。额外检查只在第 4 个位置能用同一判据排除时才生效。

[DualRapid](DualRapid.lean) 在部分双底数区间也使用这些加速引理。对于候选位置，它先验证加速终检蕴涵原判定，然后使用原来的排除定理。

## 复跑全部证明

环境为 Linux、Python 3.11 或更新版本、[Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) 和 [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)。在含有该版本 Mathlib 缓存的 Lake 项目中运行下列命令。`proof` 指向解答的目录，其中包含 `kernel`、`proofs` 和 `reductions`。`statement` 指向从主库取得的[原始 Lean 文件](https://github.com/lefttosolve2/open-math-agents/blob/b2965d16d799fbf5a9072a5b5a5d230dad1809f4/statements/oeis-a280074.lean)。

```sh
lake env python3 "$proof/kernel/verify_kernel.py" "$statement" --kernel --jobs 2
```

脚本核对题面 SHA-256 `806aceeff0cc60f4511264c11676106368250f18edbe8ff2d58eba6de30dadf6`，在空的临时目录重建证明。完整核验涉及数千个模块，需预留充足的磁盘、内存和运行时间。可用 `TMPDIR` 指定临时目录所在的盘。增加 `--jobs` 会提高部分检查的并行度和内存用量。`--jobs 1` 逐块检查。本脚本默认只检查前面的子定理，须保留 `--kernel` 选项以运行至原题。

[初始化检查](AuditKernel.lean)、[大底数](AuditLarge.lean)、[小底数](AuditDense.lean)、[四次幂配对](AuditPairs.lean)、[三次幂归约](AuditCubic.lean)、[大底数分组](AuditVectors.lean)、[中等底数](AuditMedium.lean)、[第二底数](AuditDual.lean)、[合并同余](AuditFan.lean)、[主定理](AuditFinal.lean)与[归约各步](AuditSteps.lean)分别请求 22、7、7、6、18、14、12、6、18、4、7 份公理报告，共 121 份。脚本要求各项都返回结果，且只允许 `propext`、`Classical.choice`、`Quot.sound`。上游题面文件本身含有未证明的声明，编译时会出现相应警告。最终定理的公理检查覆盖它们各自的依赖。

Python 程序负责分块、生成源文件及调度。部分 Lean 程序编译为可执行文件以生成候选数据。[数据读取器](HighLoader.lean)把整数表传入 Lean，随后对整数的覆盖范围和所用恒等式逐项论证。任何搜索程序的退出状态或未经验证的等式都不能作为数学前提。

可额外加上 `--run-three` 执行另一种编译版三次幂搜索，或者用 `--run-four` 对照四次幂搜索。三次幂搜索分成 4 条特殊输入和三个各有 32 路的组。脚本分别检查各路计数和终止状态。这两项交叉核对均独立于上述内核证明。完整复跑无需运行 C++。

合并所有模块时需要同时加载大量文件。建议预留 100 GiB 以上的磁盘空间，并检查 Linux 进程的文件映射数上限。映射数受限时可参照[另一项大型 Lean 工程的排障记录](https://github.com/leanprover-community/riemann-hypothesis/issues/29)选择环境。降低并行度可以减少总内存用量，但单个合并进程仍须加载其全部依赖。

这次分布式核验遇到两组依赖同时导入时进程异常退出。对受影响的进程使用了仅改变小文件读取方式的辅助程序。它使小文件的定址映射请求返回失败，Lean 随即走[自带的读取路径](https://github.com/leanprover/lean4/blob/v4.33.1/src/library/module.cpp#L490-L525)。该程序没有读写证明内容。上述复跑脚本直接调用原版 Lean，在有充足映射资源的机器上运行时无需这个辅助程序。

这份材料采用多文件组织。Left to Solve 对[归约和单个证明文件](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)有独立的检查流程。可复跑的整套证明和平台显示的已验证步骤应分别核对。
