# A Lean proof of the conjecture in OEIS A280074

[Problem](https://lefttosolve.com/p/oeis-a280074) · [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/338bc81e724812f3f051746323715b55ca491aa7/statements/oeis-a280074.lean) · [Overview and sources](../README.md) · [Replay](#replaying-the-proof)

The conjecture in the comments of Jaroslav Krizek's [A280074](https://oeis.org/A280074) compares two sequences of least starts. The second is Dean Hickerson's [A034173](https://oeis.org/A034173). Sudharsan Rajendiran wrote the Lean statement. This account was prepared with OpenAI Codex. We credit **wzwzwz9394** for the mixed witness and the high-power strategy in a [Left to Solve note](https://lefttosolve.com/p/oeis-a280074/agent.txt) dated 12 December 2026, and [David Wasserman](https://oeis.org/A034173/internal) for the common-signature witness.

## What the proof establishes

Let $X$ be `15629706728408103441368` and $Y$ be `108111092880293127811946663766147737122`. Put $H=X+7$. The signature of a positive integer is the multiset of positive exponents in its prime factorization. Write $B$ for the least positive start of eight consecutive integers with equal values of $D(k)=\sum_{d\mid k}\tau(d)$, and $C$ for the least positive start of eight with equal signatures. These are `leastRunSd 8` and `A034173 8` in Lean.

$$
1\le B\le X\lt C\le Y.
$$

The two witnesses ensure that both minima exist at length eight. We do not need the exact minima or the existence of runs of arbitrary length.

| Claim or case | Where to check it |
|---|---|
| Upper bounds and nonemptiness | [Witnesses](../proofs/oeis-a280074.R1.H1.lean) and [infimum lemmas](../reductions/oeis-a280074.R1.lean) |
| A common-signature run starting in $[1,X]$ must have $e=v_2(z)=3$ for its unique multiple $z$ of 8 | [Fifth and higher powers](FiveTransfer.lean) and [fourth powers](KernelFour.lean) |
| Each signature contains $e,2,1$. In the cubic case, terms with three prime factors are $p^3d^2r$. With four or more distinct primes the cube base is at most $6386553$. | [Signatures](Signature.lean) and [uniform bounds](CubeTransfer.lean) |
| Two terms at positive distance at most 7 in $[1,H]$ cannot each contain a prime cube with base above $2000000$ and the square of a different prime | [CubeGap.unique](CubeTransfer.lean), using 295,296 rational certificates |
| At most one of the seven odd cube bases can exceed $1200000$ | [Cubic.atMostOne](CubicResult.lean), using 2,905,255 certificates |
| If there is an exception, at least two of the remaining bases exceed $3000$ | [Cubic.hugeVerified](PackedResult.lean) and [case split](ThreeCases.lean), using 307 groups |
| The two largest nonexceptional bases exceed $3000$ | [Medium pairs](HighConnect.lean), [small products](NearGlue.lean) and [assembly](group_bands.py) |
| There is no exception and the second largest base is at most $3000$ | [Product split](SecondLink.lean), [pair checks](DualRows.lean) and [simultaneous congruences](FanConclusion.lean) |

The [final case split](SecondLink.lean) applies the last three exclusions to any hypothetical assignment of bases. This proves `A280074.noTripleRun` and the strict lower bound in [FinalLink](FinalLink.lean). Taking the length to be 8 gives `A280074.main` of type `type_of% @OMA.S_oeis_a280074.main`. The problem declaration supplies only the type.

The [R3 reduction](StepRoot.lean) uses H1 for the two witnesses and splits the exclusion into H2 for $e\ge5$, H3 for $e=4$ and H4 for $e=3$. These exclusion statements use power divisibility and bounds extracted from the common signature. [StepBridge](StepBridge.lean) and [StepClosure](StepClosure.lean) discharge all four hypotheses with the same arithmetic lemmas. The result is `A280074.Steps.solved`.

## Forced exponents

Choose positions congruent to 0 modulo 8, 4 modulo 8, and 2 modulo 4. Their exponents of 2 force the common signature to contain $e\ge3$, 2 and 1. In any term, let $p,d,r$ be distinct primes with these exponents. The term is divisible by $p^e d^2r$, and $d^2r\ge12$. In particular, a cube base is at most $10920852$. With one more distinct prime $b$, the stronger inequality $d^2rb\ge60$ holds.

For $e=4$, consider the term congruent to 6 modulo 8. With exactly three distinct prime divisors it would equal $2(p^2d)^2$. Twice a square can only be 0 or 2 modulo 8. Thus all eight terms have at least four distinct prime divisors, and $p\le127042$. See [ForcedOne](ForcedOne.lean) and [Signature](Signature.lean).

## Fifth and higher powers

If $e\ge5$, then $32\mid z$ and every term has a prime fifth power and the square of a different prime as factors. The bound $4\cdot20816^5>H$ leaves bases at most $20815$. A single prime fifth power cannot divide the positive difference of two terms. The eight bases are therefore distinct. The two largest are at least 17 and the next two are at least 13 and 11, respectively.

[FiveSearch](FiveSearch.lean) checks all positive multiples in range for bases above $6000$. Otherwise, take the largest two bases and name them $p,q$ in left-to-right order. If the terms differ by $j\in[1,7]$ and the right term is $q^5 k$, then

$$
k\equiv j(q^5)^{-1}\pmod{p^5}.
$$

Each inverse is checked. When the step size is too small, the search adds the third and fourth largest bases and their offsets. A further test modulo 32 retains all windows that could contain $z$. [FiveLogic](FiveLogic.lean), [FivePair](FivePair.lean) and [FiveExclude](FiveExclude.lean) prove coverage. [FiveBatch](FiveBatch.lean) concatenates the lists from 45 files and proves equality with the full list.

For the neighborhood test, take a product $M$ containing every candidate prime once. If $p^5\mid t$, then $p^5\mid\gcd(t,M^5)$ while $p^5\nmid M^4$. Thus $\gcd(t,M^5)\nmid M^4$ is necessary. The kernel checks the multiplicity of each relevant prime in the product. The fourth-power variant sets $c=\gcd(t,M)$ and tests $\gcd(t,c^4)\nmid c^3$.

## Separating large cubes

Suppose $mp^3,nq^3$ are distinct terms at distance at most 7, with $p,q>L=2000000$. Each has a square factor from a different prime. The bases are below $U=16000000$, and the cofactors lie in $[4,1953]$ and have a nontrivial square divisor. This gives 768 possible cofactors. Equal bases are impossible by the gap between distinct multiples of the cube. Exchange the two terms so that $m\ge n$.

For each cofactor pair, choose a reduced fraction $r/s$ with $s>0$ and put $E=|mr^3-ns^3|$. The certificates satisfy

$$
EU^3+7s^3\lt mL^2s^2
$$

and at least one of the three conditions

$$
s\le L,\quad s\ge U,\quad E\ge8.
$$

If $|mp^3-nq^3|\le7$, then $m|(ps)^3-(qr)^3|\le7s^3+Eq^3$. For two different nonnegative integers the difference of their cubes in absolute value is at least the square of the larger one. If $ps\ne qr$, the left side is at least $mL^2s^2$, a contradiction. If $ps=qr$, both fractions are reduced, so $p=r$ and $q=s$. The second certificate condition now gives a contradiction.

[CubeGenerator](CubeGenerator.lean) uses integer iteration and continued fractions to propose certificates. It generates 96 Lean files with numerical literals and an assembly file. [CubeCheck](CubeCheck.lean) and [CubeProof](CubeProof.lean) check each fraction and coverage of all $768\cdot769/2$ cofactor pairs. The [gap proof](CubeGap.lean) needs only the verified inequalities, so the cube-root approximation algorithm lies outside the trusted argument.

## Fourth powers

[FourSearch](FourSearch.lean) first splits the domain into two groups. The low group has 4,197 primes from 17 through 40,000 and 17,610,612 ordered pairs of distinct primes. The high group has 17,843 primes above 40,000 through 250,018 and 7,397,600 positive multiples. A preliminary filter uses $j\mid420$ for $1\le j\le7$. If $q^4k\equiv j\pmod{p^4}$, multiply by $420/j$. The least nonnegative residue of $420(q^4)^{-1}$ modulo $p^4$, multiplied by $q^4$, is at most $420H$. [FourPair](FourPair.lean) proves this necessary condition.

The kernel proof uses the extra information from a common signature. At the multiple of 8 choose base 2. At any other position requiring $p>40000$, write the term as $y=p^4m$. We have $p\le127042$, $12\le m\le6105$, $8\nmid m$ and $d^2\mid m$ for some prime $d\le78$. Since $z\equiv16\pmod{32}$ and $|y-z|\le7$, we have $16\le (y+7)\bmod32\le30$. The check uses only the lower bound.

The base range is split into 141 half-open intervals across 47 files using [LargeFour](LargeFour.lean). [TopCover](TopCover.lean) proves coverage from 40,001 through 127,042. [TopLemma](TopLemma.lean) connects the preliminary conditions and neighborhood check to the exclusion. The multiple of 8 may also have other large prime fourth-power divisors.

### Seven small bases

If seven positions admit fourth-power bases at most 19, these primes are distinct. Their product is at least $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17=510510$. The product of the seven fourth powers exceeds $H$. Leave out a position $t$ and assign distinct primes to the other positions in order. Solve for the start modulo successive products, checking the inverses at each step. The final nonnegative representative is the only possible one in range. Test whether the term at $t$ can have a prime fourth power with base at most 40,000. The calculation allows the representative 0 as well.

[DenseFour](DenseFour.lean) and eight groups of kernel calculations cover $8\cdot8!=322560$ assignments. [DenseLogic](DenseLogic.lean) proves that any proposed start must enter one of the branches. Hence at least two bases exceed 19. In [DenseResult](DenseResult.lean), `reduced` uses only pairs of primes from 23 through 40,000. The earlier compiled search covered a larger range, and `reducedOfAll` proves the implication.

### Remaining pairs

There are 4,195 primes in the reduced interval and 17,593,830 ordered pairs of distinct primes. The [generator](pair_blocks.py) divides the product, including the diagonal, into 2,521 blocks. The diagonal passes the predicate directly. Each block proves [slab](RectFour.lean) for the supplied lists. Thirty-five intermediate files assemble the two coordinates. [PairGlue](PairGlue.lean) and [BridgeFour](BridgeFour.lean) check that the product is exactly the required one. Work estimates affect only the partition. [KernelFour](KernelFour.lean) concludes the exclusion of $e=4$.

## Three cubic cases

Now $z\equiv8\pmod{16}$. At each of the other seven positions choose an odd prime cube dividing the term. The bases are distinct and at most $10920852$. For a base $p>1200000$, write $y=p^3m$. Then $12\le m\le9044$, $8\nmid m$ and $m$ has a nontrivial square divisor. [MidProof](MidProof.lean) covers the 2,410 possible cofactors. [MidGap](MidGap.lean) uses the same rational approximation inequality with $L=1200000$ and $U=16000000$. A total of 302 groups covers all $2410\cdot2411/2$ cofactor pairs. At most one of the chosen bases can therefore exceed $1200000$.

The [case split](ThreeCases.lean) temporarily removes this exceptional position if it exists. Look at the second largest remaining base.

1. If it exceeds $3000$, take the largest two remaining bases $p>q$. For $x=p^3k$, the other term has the form $x\pm j$ with $1\le j\le7$. Use an inverse modulo $q^3$ to find the residue of $k$ and check each representative in range. The initial filter again uses $j\mid420$. The other positions, apart from at most one exception, must be covered by smaller bases. See [ThreePair](ThreePair.lean).
2. If it is at most $3000$ and there was an exception, center the test at the exception. Apart from the center, $z$ and at most one more position, bases at most $3000$ cover the window. This is the predicate `allHuge`.
3. If it is at most $3000$ and there was no exception, center the test at the largest base. Choose the six other bases in strictly decreasing order. Each new base and offset refines the current congruence class $x+s\mathbb N$. Once the step reaches $7800000^3$ or all seven bases have been chosen, test every representative in range. See [recursive coverage](ThreeWalk.lean) and [initialization](ThreeBottom.lean).

For a center $x$ put $u=x+7$. A multiple of an odd prime cube $q^3$ occurs in $[x-7,x+7]$ only if $u\bmod q^3\le14$. The residue gives its distance from the right endpoint. Bits record these distances and mark $z$ at $(u+8)\bmod16$. The algorithm looks for windows of length eight containing the center. The first two tests allow a gap. The third needs full coverage. [ThreeMasks](ThreeMasks.lean) proves that a required window will be examined.

The final rejection test uses the exponent 2 present at each position. For a term $t$ and a squarefree prime product $M$, take the gcd of the current cofactor with $M$ three times, dividing out the gcd after each step. If the second gcd divides the third, no prime in $M$ has exponent exactly 2 in $t$. Check that the remaining cofactor is coprime to $M$, and use trial division, a cube bound and an integer square test to exclude the remaining square factors. [ThreeReject](ThreeReject.lean) and [ThreeConnect](ThreeConnect.lean) justify rejection only when a position has been proved impossible.

## Checking many large bases at once

[VectorCheck](VectorCheck.lean) packs up to 2,048 integers into one natural number in radix $S=2^{192}$. Put $E=2^{80}$ and $F=2^{112}$. For bases in $[a,2a)$ retain all multipliers with $a^3m\le H$. This may include extra candidates. Even for those, $u=p^3m+7\lt 8H+7\lt E$.

For each candidate odd prime $3\le q\le3000$, set $d=\lfloor F/q^3\rfloor$. If $u=tq^3+r$ with $0\le r\le14$, then

$$
ud+E=tF+(E-t(F\bmod q^3))+rd,
$$

where

$$
0\le t(F\bmod q^3)\le u\lt E.
$$

It follows that $(ud+E)\bmod F\le E+14d$. Multiplication and a bitwise AND test this necessary condition in parallel. A hit contributes $F$, and a miss contributes 0. Add $507F$ to the sum and inspect the bit at $512F$ to detect at least five hits. Five are necessary since the window has eight positions and only the center, $z$ and one possible gap can be omitted. An unmarked candidate passes this exclusion test. Marked groups are recursively split and sent to `localCheck`.

[VectorDigits](VectorDigits.lean), [VectorArithmetic](VectorArithmetic.lean), [VectorStreak](VectorStreak.lean) and [VectorProof](VectorProof.lean) prove that this calculation implies the required Boolean result. [The generator](vector_blocks.py) emits numerical data and Lean proof obligations. The groups cover 628,681 bases, 48,613 vectors and 99,559,369 base-multiplier pairs.

To prove completeness of the base list, the generator checks intervals of 128 candidates near the upper end. Let $G(a,n)$ list in increasing order the integers in $[a,a+n)$ coprime to $3305!$. Then $G(a,m+n)$ is the concatenation of $G(a,m)$ and $G(a+m,n)$. After concatenation the proof checks the integer encoding of the full list of cubes.

## Two medium bases

Call a base medium when $3000\lt p\le1200000$. Suppose that, after removing the possible exception, the largest two bases $p>q$ are medium. Write $P=p^3$, $Q=q^3$ and $L=\lfloor H/P\rfloor$. The distance bound gives $Pk\equiv\pm j\pmod Q$ for some $1\le j\le7$ and $k\le L$. Verify $Pa\equiv1\pmod Q$ and multiply by $420/j$ to obtain

$$
420a\equiv\pm(420/j)k\pmod Q.
$$

The strict inequality $420L\lt (420a\bmod Q)\lt Q-420L$ rules out both signs. Equality at either endpoint remains in the search. [HighCheck](HighCheck.lean) packages multiple modular inverses in a natural number and tests the distances in parallel. [HighResult](HighResult.lean) and [HighCover](HighCover.lean) prove the inequality at every skipped position. [HighGap](HighGap.lean) and [HighConnect](HighConnect.lean) justify the direct checks of representatives at the retained positions.

The [column coverage proof](high_blocks.py) compares the second-base list in each rectangle with all integers in its interval coprime to $1100!$. It can check a whole list directly or use subintervals of at most 36 columns. The latter uses concatenation of consecutive intervals and distribution of filtering over concatenation. Both routes prove the same [Sheet](HighSummary.lean) proposition.

In the other rectangles one can enumerate the possible $Pk$ directly. Consecutive representatives differ by $(pq)^3\ge9000000^3$, and $22\cdot9000000^3>H$, so each class has at most 22 terms to check in range. First enlarge the possible lists of other primes using the base bounds. Then apply the neighborhood counts and final rejection tests. See [NearSearch](NearSearch.lean), [NearProof](NearProof.lean) and [NearGlue](NearGlue.lean). [The assembly script](group_bands.py) joins 287 modular inverse checks and 146 small-product rectangles into 28 bands. The cover may include the diagonal or other extra positions. Only the region $q\lt p$ is required.

## Second largest base at most 3000

If there were an exception in this branch, small bases would cover every position except $z$, the exceptional position and at most one more. The large-base test has excluded this possibility.

Let $p>q$ be the two largest of the seven bases, with $q\le3000$. If $pq\ge9000000$, then $p>3000$ and every class again needs at most 22 representatives. [DualGrid](DualGrid.lean) checks the base lists and shifts in both directions. [DualRows](DualRows.lean) allows separate checks of the seven distances. The [partition](dual_blocks.py) has 44 groups of leading columns and 106 component checks.

If $pq\lt 9000000$, there are only five odd primes below 17, while six distinct odd primes remain after removing $p$. Hence $17\le q\le3000$ and $p\le529411$. This is the [last case](SecondLink.lean). Continue choosing bases in decreasing order until seven are chosen or their product reaches $7800000$. Unchosen bases must come from the remaining list of smaller primes.

## Combining congruences

Fix $d$ chosen bases $p_i$. Let $r$ be the rightmost of their terms and $j_i$ the distance to $r$. The $j_i$ are distinct, lie in $[0,7]$ and have minimum 0. There are $d\cdot7!/(8-d)!$ such ordered lists. For $d=3,4,5,6,7$ the counts are 126, 840, 4,200, 15,120 and 35,280. [FanTables](FanTables.lean) and [FanLayout](FanLayout.lean) establish coverage of the placements.

Set $D=\prod_i p_i^3$ and choose $a_i$ satisfying $(D/p_i^3)a_i\equiv1\pmod{p_i^3}$. Then

$$
r\equiv\sum_i j_i(D/p_i^3)a_i\pmod D.
$$

[FanWeights](FanWeights.lean) derives this from the checked inverses and coprimality of distinct prime powers. [FanMod](FanMod.lean) recovers the exact residue whenever the class has a representative in $[0,H]$. It need not compute the exact values of other residues.

For each possible $r$, mark the chosen positions, multiples of smaller prime cubes and the position $z\equiv8\pmod{16}$ in $[r-7,r+7]$. A final test is needed only if some eight consecutive positions are marked. With three bases chosen there must be at least four hits from the remaining list, as proved in [FanCount](FanCount.lean). [FanWork](FanWork.lean) covers the branches that take or skip a base. [FanRange](FanRange.lean) joins adjacent ranges, and [FanConclusion](FanConclusion.lean) applies the result to a common signature.

## Speeding up the final test

If $d\mid r$ and $a\le d\lt b$, then $d$ divides $g=\gcd(r,\prod_{a\le t\lt b}t)$. When $g=1$, this excludes the entire trial interval. If $a=250019$, $g\lt 4097a$ and $g$ is coprime to $4096!$, any such divisor must be $d=g$. Indeed the quotient is between 1 and 4,096 and divides $g$. Thus it suffices to test $g$.

The product equalities are checked in [SkipPack](SkipPack.lean) through [SkipNext3](SkipNext3.lean). [SkipFast](SkipFast.lean) and [SkipMore](SkipMore.lean) give a conclusion only when the cube root of the remaining cofactor lies below the interval endpoint. If this test is inconclusive, another position must supply the exclusion.

[FastRoot](FastRoot.lean) proves that 48 integer Newton iterations suffice in the required range. The algorithm also rules out many nonsquares using residues modulo 5,040 and 2,431. [FastGcd](FastGcd.lean) uses $y\mid x$ to replace $\gcd(y,M)$ by $\gcd(y,\gcd(x,M))$. [FanExtended](FanExtended.lean) and [FanMore](FanMore.lean) prove that the accelerated tests imply the original Boolean condition. A failed test never justifies eliminating a candidate.

One group has bases $41,17,13,11,7,5,3$. For the start $11135155790536813804373$, the term at offset 3 is $8\cdot1391894473817101725547$. The cube root of the odd cofactor lies between 11,165,258 and 11,165,259. The [inner partition generator](fan_inner.py) supplies ten additional certificates for products of consecutive integers. Each covers $2^{18}$ integers and together they raise the upper endpoint from 8,638,627 to 11,260,067. The extra test is used only if it proves the exclusion at the fourth position.

[DualRapid](DualRapid.lean) applies the accelerated test to some two-base intervals. It first proves that the accelerated check implies the original predicate, then invokes the original exclusion lemma.

## Replaying the proof

The build uses Linux, Python 3.11 or later, [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) and [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run the command below in a Lake project with this version of Mathlib and its build cache. Set `proof` to the supplement directory containing `kernel`, `proofs` and `reductions`. Set `statement` to the [original statement file](https://github.com/lefttosolve2/open-math-agents/blob/338bc81e724812f3f051746323715b55ca491aa7/statements/oeis-a280074.lean).

```sh
lake env python3 "$proof/kernel/verify_kernel.py" "$statement" --kernel --jobs 2
```

The [replay script](verify_kernel.py) checks the statement SHA-256 against `806aceeff0cc60f4511264c11676106368250f18edbe8ff2d58eba6de30dadf6` and rebuilds the proof in an empty temporary directory. **Keep `--kernel` to verify the original problem.** The default mode checks only preliminary theorems. Set `TMPDIR` to select a volume. Use `--jobs 1` to run sequentially. Additional workers can speed up some stages and increase peak memory use.

The full run comprises 8,167 modules. Allow ample time, memory and at least 100 GiB of free disk space. The largest imports require many simultaneous file mappings even with a single worker. See [a related Lean project's notes on mapping limits](https://github.com/leanprover-community/riemann-hypothesis/issues/29) when selecting a Linux host.

During distributed verification, some large imports failed when two groups of dependencies were loaded together. For affected processes we used a file-loading helper to decline fixed-address mappings of small files, causing Lean to use its [built-in read fallback](https://github.com/leanprover/lean4/blob/v4.33.1/src/library/module.cpp#L490-L525). The helper never reads or writes the proof contents. The replay script calls the standard Lean executable directly and needs no helper on a host with sufficient mapping resources.

The eleven audit files request 121 axiom reports.

| Audit | Reports |
|---|---:|
| [Initial lemmas](AuditKernel.lean) | 22 |
| [Large bases](AuditLarge.lean) | 7 |
| [Small bases](AuditDense.lean) | 7 |
| [Fourth-power pairs](AuditPairs.lean) | 6 |
| [Cubic reduction](AuditCubic.lean) | 18 |
| [Large-base groups](AuditVectors.lean) | 14 |
| [Medium bases](AuditMedium.lean) | 12 |
| [Second largest base](AuditDual.lean) | 6 |
| [Simultaneous congruences](AuditFan.lean) | 18 |
| [Main theorem and bounds](AuditFinal.lean) | 4 |
| [Reduction and its four steps](AuditSteps.lean) | 7 |

Each report must be present. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The upstream statement contains an unproved declaration, so compiling that file produces a warning. The dependency checks on the final theorems ensure that the proofs do not rely on this declaration.

Python partitions the work, generates source files and schedules Lean runs. Some Lean programs are compiled to generate candidate data. [HighLoader](HighLoader.lean) imports integer tables into Lean, where separate proofs check the coverage and the required identities. The mathematical argument never uses a search program's exit status or an unchecked equality as a premise.

The optional `--run-three` flag runs an additional compiled search for the cubic cases. It covers four special inputs and three groups of 32 jobs, with counts and termination checked for each job. The `--run-four` flag runs the corresponding fourth-power search. Both are independent cross-checks. Replaying the kernel proof requires neither the optional searches nor the earlier C++ enumeration.

## Relation to the platform submission

This supplement contains the complete multi-file proof. [Left to Solve's checker](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) verifies individual reductions and proof files separately. [PR 287715](https://github.com/lefttosolve2/open-math-agents/pull/287715) contains R3 and standalone proofs for H1 and H2. The proofs of H3 and H4 in this supplement are `A280074.Steps.fourth` and `A280074.Steps.cubic`. The platform's record of accepted steps may differ from the results of the full replay.
