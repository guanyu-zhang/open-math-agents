# OEIS A280074 and A034173 differ at length eight

[Left to Solve problem](https://lefttosolve.com/p/oeis-a280074) · [Original Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/338bc81e724812f3f051746323715b55ca491aa7/statements/oeis-a280074.lean) · [Proof guide and replay instructions](kernel/README.md) · [Main theorem](kernel/FinalLink.lean)

The Lean statement is due to Sudharsan Rajendiran. The proof and exposition were prepared with OpenAI Codex. The two numerical witnesses are credited below. This work has not been peer reviewed and makes no claim of priority.

## The conjecture

Write $\tau(d)$ for the number of positive divisors of $d$, and set $D(k)=\sum_{d\mid k}\tau(d)$. The prime signature $s(k)$ is the multiset of positive exponents in the prime factorization of $k$. The multiset keeps repetitions and forgets which primes occur.

For a positive integer $r$, let $S_f(r)$ be the set of all positive integers $k$ such that

$$
f(k+i)=f(k)\quad(0\le i\lt r)
$$

for every integer $i$ in the indicated range. The least starting points for the two functions are

$$
B(r)=\min S_D(r),\quad C(r)=\min S_s(r).
$$

Jaroslav Krizek's [A280074](https://oeis.org/A280074) lists starts of adjacent pairs with equal $D$ values. Its **comment** asks about the sequence $B$ of least starts and conjectures that it differs from Dean Hickerson's [A034173](https://oeis.org/A034173), the sequence $C$. The formal statement uses `sInf` in the natural numbers for each minimum and asks for a positive length at which the two values differ.

**Theorem.** Let $X$ be `15629706728408103441368` and $Y$ be `108111092880293127811946663766147737122`. Then

$$
1\le B(8)\le X\lt C(8)\le Y.
$$

This proves the conjecture without computing either minimum exactly. Both sets are nonempty at length eight, as the two witnesses below show. We need no assumption about the existence of runs of other lengths.

## Two upper bounds

Each prime with exponent $e$ contributes $1+2+\cdots+(e+1)=\binom{e+2}{2}$. Multiplying these contributions gives

$$
D(k)=\prod_{e\in s(k)}\binom{e+2}{2}.
$$

This is the ternary divisor function [A007425](https://oeis.org/A007425). Equal prime signatures imply equal $D$ values. Two different signatures can also give the same value.

$$
(3,1,1,1)\longmapsto 10\cdot3^3=270,
$$

$$
(4,2,1)\longmapsto 15\cdot6\cdot3=270.
$$

In a [public Left to Solve note](https://lefttosolve.com/p/oeis-a280074/agent.txt) dated 12 December 2026, 10:29 UTC, **wzwzwz9394** supplied the start $X$, several necessary conditions for a common signature, and partial exclusions. We use that witness here. The lemmas `row0` through `row7` in the [witness proof](proofs/oeis-a280074.R1.H1.lean) verify these factorizations, including recursive certificates of primality.

| $i$ | Prime factorization of $X+i$ |
|---:|---|
| 0 | $2^3 \cdot 68711 \cdot 245521 \cdot 115809964541$ |
| 1 | $7^3 \cdot 3 \cdot 123007 \cdot 123482560884923$ |
| 2 | $13^3 \cdot 2 \cdot 5 \cdot 711411321274834021$ |
| 3 | $31^3 \cdot 153059 \cdot 1216087 \cdot 2818657$ |
| 4 | $3^4 \cdot 2^2 \cdot 48239835581506492103$ |
| 5 | $17^3 \cdot 61 \cdot 64567 \cdot 807725180183$ |
| 6 | $11^3 \cdot 2 \cdot 37 \cdot 158686891875729521$ |
| 7 | $5^3 \cdot 3 \cdot 153581513 \cdot 271381738129$ |

Hence $B(8)\le X$. The fact that the signatures at $X$ are mixed leaves open the possibility of an earlier common minimum. Ruling out every common-signature start up to and including $X$ is the main work of the proof.

[David Wasserman's note on A034173](https://oeis.org/A034173/internal) dated 5 January 2019 gives the start $Y$. The lemmas `row8` through `row15` verify that the signatures of $Y$ through $Y+7$ are all $(3,2,1,1,1)$. This proves $C(8)\le Y$.

## The strict lower bound

In any eight consecutive integers exactly one is divisible by 8, and exactly one is congruent to 4 modulo 8. Their signatures contain an exponent $e\ge3$ and an exponent 2, respectively. A common signature must contain both. Thus every term $u$ satisfies the following condition $P(u)$. There exist distinct primes $p$ and $q$ such that

$$
p^3\mid u\quad\text{and}\quad q^2\mid u.
$$

We can also use the fact that one exponent is **exactly** 2 in each term. Write $z$ for the unique multiple of 8 in the run. The proof splits according to $v_2(z)$.

- If $v_2(z)\ge5$, use the two largest fifth-power bases and the congruences imposed by distances at most 7.
- If $v_2(z)=4$, bound the relevant primes and cofactors using the common signature. Then check pairs of fourth powers and prove coverage of every pair.
- If $v_2(z)=3$, the seven other positions need cubes of seven distinct odd primes. A rational approximation argument rules out two bases above $1{,}200{,}000$. Congruence checks handle the possible distributions of the remaining bases. A final test uses the exact exponent 2.

The [proof guide](kernel/README.md) explains the case splits, the finite certificates and the coverage lemmas. The proof uses necessary conditions stronger than $P$ and does not need to rule out every run satisfying $P$ alone.

## Lean results

[FinalLink](kernel/FinalLink.lean) proves the displayed bounds as `A280074.separation`. The theorem `A280074.main` has exactly the type of `OMA.S_oeis_a280074.main` in the problem statement.

A second derivation uses the [four-step reduction R3](kernel/StepRoot.lean). [StepBridge](kernel/StepBridge.lean) and [StepClosure](kernel/StepClosure.lean) prove all four hypotheses and combine them into `A280074.Steps.solved`, again with the original type. The two derivations share arithmetic lemmas and run in the same build.

The earlier [R1 reduction](reductions/oeis-a280074.R1.lean) supplies the witness framework and preliminary lemmas. R1.H2 would exclude runs using only $P$. Neither final theorem assumes R1.H2.
