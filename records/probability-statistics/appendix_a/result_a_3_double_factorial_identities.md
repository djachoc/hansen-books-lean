[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.3 double factorial identities)

**Depends on:** Definition A.8, Definition A.9

**Regime.** deterministic; positive integers n and m

**Delivers.** product, recurrence, and factorial representations for even and odd double factorials

**Statement.**
For even $n$

$$
    n!!=\prod _ {i=1}^{n / 2} 2 i .
$$

For odd $n$

$$
    n!!=\prod _ {i=1}^{(n+1) / 2}(2 i-1) .
$$

The double factorial satisfies the recurrance property $n!!=n \times(n-2)!!$

The double factorial can be written in terms of the factorial as follows. For even and odd integers we have:

$$
    \begin{aligned}
    (2 m)!! & =2^{m} m! \cr
    (2 m-1)!! & =\frac{(2 m)!}{2^{m} m!}
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of double factorial identities): Exact integer domains and proofs from `Definition A.8` and `Definition A.9` (`Nat.doubleFactorial` in `Mathlib`; used for even standard normal moments $𝔼[Z^{2m}] = (2m - 1)!!$ in `Theorem 5.4`): (1) For any even integer $n = 2m$ with $m \ge 1$ (and at $m = 0$ under the empty-product convention $\prod _ {i=1}^{0} 2i = 1 = 0!!$), $\lceil n/2 \rceil - 1 = m - 1$, and reindexing $j = m - i$ reverses $(2m)!! = \prod _ {i=0}^{m-1}(2m - 2i) = \prod _ {j=1}^{m} (2j)$. (2) For any positive odd integer $n = 2m - 1$ with $m \ge 1$, $\lceil (2m - 1)/2 \rceil - 1 = m - 1$, and reindexing $j = m - i$ gives $(2m - 1)!! = \prod _ {i=0}^{m-1}(2m - 1 - 2i) = \prod _ {j=1}^{m}(2j - 1)$. (3) Under `Definition A.9` (which defines $k!!$ only for integers $k \ge 0$), the recurrence $n!! = n \times (n - 2)!!$ (`Nat.doubleFactorial_add_two` in `Mathlib`) holds for all integers $n \ge 2$: at $n = 2$, $2!! = 2 = 2 \times 0!!$, while for $n \ge 3$ separating $i = 0$ and setting $k = i - 1$ (using $\lceil n/2 \rceil - 1 = \lceil (n - 2)/2 \rceil$) gives $n!! = n \prod _ {k=0}^{\lceil (n-2)/2 \rceil - 1}((n - 2) - 2k) = n \times (n - 2)!!$ (extending to $n = 1$ requires adopting the convention $(-1)!! := 1$). (4) For $m \ge 0$, factoring ${2}$ out of each of the $m$ factors in $(2m)!! = \prod _ {j=1}^{m}(2j)$ gives $(2m)!! = 2^{m}\prod _ {j=1}^{m} j = 2^{m}m!$ (`Nat.doubleFactorial_two_mul`); for $m \ge 1$, partitioning $\lbrace1, \dots, 2m\rbrace$ into its $m$ even and $m$ odd elements gives $(2m)! = (\prod _ {j=1}^{m} 2j)(\prod _ {j=1}^{m}(2j - 1)) = 2^{m}m!(2m - 1)!!$, and dividing by $2^{m}m! \gt 0$ yields $(2m - 1)!! = (2m)!/(2^{m}m!)$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 71-92; manuscript p. 373.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L412-L425)
