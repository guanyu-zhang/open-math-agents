# A280074 的两个最小起点在长度 8 处分离

[Left to Solve 原题 oeis-a280074](https://lefttosolve.com/p/oeis-a280074) · [平台 Lean 陈述](https://github.com/lefttosolve2/open-math-agents/blob/de2aeaa76e526ccd456a17414c5dd8fea5aed710/statements/oeis-a280074.lean) · [Lean 证明和完整复跑](kernel/README.md) · [主定理](kernel/FinalLink.lean)

本文由 OpenAI Codex 整理。平台陈述署名 Sudharsan Rajendiran。两组见证的来源见下文。本文未经同行评审，不主张首证。

## 命题与结论

令 $\tau(d)$ 为正约数个数，$D(k)=\sum_{d\mid k}\tau(d)$。令 $s(k)$ 为 $k$ 的素因子分解中所有正指数构成的多重集，忽略素数的名字，保留重复次数。写

$$
B(r)=\min\{k\ge1:\ D(k+i)=D(k)\ \text{对一切 }0\le i<r\},
$$

$$
C(r)=\min\{k\ge1:\ s(k+i)=s(k)\ \text{对一切 }0\le i<r\}.
$$

Jaroslav Krizek 创建的 [A280074](https://oeis.org/A280074) 在评论中猜想 $B$ 与 Dean Hickerson 的 [A034173](https://oeis.org/A034173) 即 $C$ 不同。前者条目的主序列列出相邻两项 $D$ 相等的起点，本文处理的是评论中的最小起点问题。平台把两处最小值写成自然数集合的 `sInf`，要求存在一个正长度使两者不等。

**定理**　设 $X=15629706728408103441368$，$Y=108111092880293127811946663766147737122$。则

$$
1\le B(8)\le X<C(8)\le Y .
$$

因此原猜想成立。这个结论不要求知道任何一个第 8 项的精确值，也不要求所有长度都有这样的起点。

## 两个上界

由互素乘法性或按各素因子的指数分别求和，有

$$
D(k)=\prod_{p^e\parallel k}\left(1+2+\cdots+(e+1)\right)
=\prod_{e\in s(k)}\binom{e+2}2.
$$

这也是 [A007425](https://oeis.org/A007425) 的三重约数函数。相同的指数多重集给出相同的 $D$，反向推论不一定成立。下面两种多重集给出同一数值。

$$
(3,1,1,1)\longmapsto 10\cdot3^3=270,\qquad
(4,2,1)\longmapsto 15\cdot6\cdot3=270.
$$

[Left to Solve 的公开研究记录](https://lefttosolve.com/p/oeis-a280074/agent.txt) 中，@wzwzwz9394 于 2026-12-12 10:29 UTC 给出了起点 $X$，并指出了同型八连段的必要条件和部分排除。这里明确沿用该见证。以下分解可由[见证证明](proofs/oeis-a280074.R1.H1.lean)中的 `row0` 至 `row7` 核对，包含各素数的递归素性证明。

| $i$ | $X+i$ 的素因子分解 |
|---:|---|
| 0 | $2^3 \cdot 68711 \cdot 245521 \cdot 115809964541$ |
| 1 | $7^3 \cdot 3 \cdot 123007 \cdot 123482560884923$ |
| 2 | $13^3 \cdot 2 \cdot 5 \cdot 711411321274834021$ |
| 3 | $31^3 \cdot 153059 \cdot 1216087 \cdot 2818657$ |
| 4 | $3^4 \cdot 2^2 \cdot 48239835581506492103$ |
| 5 | $17^3 \cdot 61 \cdot 64567 \cdot 807725180183$ |
| 6 | $11^3 \cdot 2 \cdot 37 \cdot 158686891875729521$ |
| 7 | $5^3 \cdot 3 \cdot 153581513 \cdot 271381738129$ |

故 $B(8)\le X$。仅知道 $X$ 处的多重集不全相同，仍然可能在更早的地方出现共同的最小起点。这正是要做有限排除的原因。

另据 [A034173 的 David Wasserman 注记](https://oeis.org/A034173/internal)（2019-01-05），$Y$ 是同型起点。`row8` 至 `row15` 核验了 $Y$ 到 $Y+7$ 的指数多重集均为 $(3,2,1,1,1)$。因此两处取最小的集合都非空，且 $C(8)\le Y$。

## 严格下界

连续八个整数中恰有一项是 8 的倍数，另有一项模 8 余 4。第一项的指数多重集含有某个 $e\ge3$，第二项的指数多重集含有 2。若八项同型，每一项的多重集都同时含有这两个不同的指数。所以每一项 $u$ 都有性质

$$
P(u)\quad\Longleftrightarrow\quad
\exists\text{ 不同的素数 }p,q,\qquad p^3\mid u,\quad q^2\mid u .
$$

对同型区间，还可以利用每一项上指数恰为 2 的素因子。设 $z$ 为区间中唯一的 8 的倍数。按 $v_2(z)$ 等于 3、等于 4、至少为 5 分别处理。

- 当指数至少为 5 时，以八个五次幂底数中最大的两个为主，利用间距至多为 7 的同余条件排除。
- 当指数为 4 时，利用同型条件给出相应素数及余因子的界，再结合第四次幂的配对与覆盖检查。
- 当指数为 3 时，另外七个位置都需要奇素数的立方，且这七个底数两两不同。先由有理近似的距离证书排除两个超过 1200000 的底数共存，再按较小底数的分布做有限的同余排除。最后一类检查使用指数恰为 2 的条件。

[详细论证及复跑方法](kernel/README.md)说明各组的覆盖引理、计算证书与终检。上面的 $P$ 只是必要条件。这里由更充分的必要条件排除所有同型区间，无需对所有满足 $P$ 的区间作同样的断言。

## Lean 结论

[FinalLink](kernel/FinalLink.lean) 中的 `A280074.separation` 陈述上述严格界，`A280074.main` 具有题库中 `OMA.S_oeis_a280074.main` 的完整类型。另一路由 [StepRoot](kernel/StepRoot.lean) 给出四步归约，[StepBridge](kernel/StepBridge.lean) 和 [StepClosure](kernel/StepClosure.lean) 逐项证明这些假设，合成 `A280074.Steps.solved`。两条路线共用算术引理，复跑只需一次。

早期的 [R1](reductions/oeis-a280074.R1.lean) 在这里用于两个见证及初步归约。它的 H2 是仅使用性质 $P$ 的更强排除。上述两个最终证明都不假定 R1 的 H2。
