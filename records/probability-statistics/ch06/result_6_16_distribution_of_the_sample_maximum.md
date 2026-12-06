[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.16 distribution of the sample maximum)

**Depends on:** Definition 6.1, Definition 6.12

**Regime.** i.i.d. observations with common distribution function F, no moment condition.

**Delivers.** Distribution function of the largest order statistic.

**Statement.**

$$
    ℙ\left[X _ {(n)} \leq x\right]=ℙ\left[\bigcap _ {i=1}^{n}\left\lbrace X _ {i} \leq x\right\rbrace\right]=\prod _ {i=1}^{n} ℙ\left[X _ {i} \leq x\right]=F(x)^{n} .
$$

**Proof.**
The easiest to analyze is the maximum $X _ {(n)}$.
Since $\left\lbrace X _ {(n)} \leq x\right\rbrace$ is the same as $\left\lbrace X _ {i} \leq x\right\rbrace$ for all $i$,

$$
    ℙ\left[X _ {(n)} \leq x\right]=ℙ\left[\bigcap _ {i=1}^{n}\left\lbrace X _ {i} \leq x\right\rbrace\right]=\prod _ {i=1}^{n} ℙ\left[X _ {i} \leq x\right]=F(x)^{n} .
$$

**Note (addendum).** Mathematical completion: Holds for any $n \ge 1$ and any real-valued i.i.d. sample with arbitrary distribution function $F$ (Bass (2024, Definition (i.i.d.)); David and Nagaraja (2003, Equation (2.1.1))), requiring neither continuity of $F$ nor finite moments, since $\lbrace X _ {(n)} \le x\rbrace = \bigcap _ {i=1}^{n}\lbrace X _ {i} \le x\rbrace$ holds pointwise even in the presence of ties; symmetrically, for the sample minimum $X _ {(1)}$, $\lbrace X _ {(1)} \gt x\rbrace = \bigcap _ {i=1}^{n}\lbrace X _ {i} \gt x\rbrace$ gives $ℙ[X _ {(1)} \le x] = 1 - (1 - F(x))^{n}$ for every real distribution function $F$.

**Note.** The preceding sentence identifies the maximum event with an intersection of sample events. The display factors its probability. Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 612-614; proof lines 609-614; manuscript p. 142.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L120-L147). Also: [`result_6_16_distribution_sample_maximum_orderStat`](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L149-L173)
