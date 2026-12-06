[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.16 second-largest order statistic)

**Depends on:** Definition 6.1, Definition 6.12

**Regime.** i.i.d. observations with common distribution function F, no moment condition.

**Delivers.** The probability that exactly one observation exceeds x, which the text prints as the distribution function of the second-largest order statistic.

**Statement.**

$$
    ℙ\left[X _ {(n-1)} \leq x\right]=n ℙ\left[\bigcap _ {i=1}^{n-1}\left\lbrace X _ {i} \leq x\right\rbrace \cap\left\lbrace X _ {n}\gt x\right\rbrace\right]=n \prod _ {i=1}^{n-1} ℙ\left[X _ {i} \leq x\right] \times ℙ\left[X _ {n} \leq x\right]=n F(x)^{n-1}(1-F(x)) .
$$

**Proof.**
Next, observe that the $n-1$ order statistic satisfies $X _ {(n-1)} \leq x$ if $\left\lbrace X _ {i} \leq x\right\rbrace$ for $n-1$ observations and $\left\lbrace X _ {i}\gt x\right\rbrace$ for one observation.
As there are exactly $n$ such configurations

$$
    ℙ\left[X _ {(n-1)} \leq x\right]=n ℙ\left[\bigcap _ {i=1}^{n-1}\left\lbrace X _ {i} \leq x\right\rbrace \cap\left\lbrace X _ {n}\gt x\right\rbrace\right]=n \prod _ {i=1}^{n-1} ℙ\left[X _ {i} \leq x\right] \times ℙ\left[X _ {n} \leq x\right]=n F(x)^{n-1}(1-F(x)) .
$$

**Note (printed slip).** In the middle expression of the display the last factor is printed as P[Xₙ ≤ x]; read P[Xₙ > x], the probability of the event {Xₙ > x} that stands in the expression before it.

**Note (addendum).** The display gives n F(x)ⁿ⁻¹(1 − F(x)) as the distribution function of the second-largest order statistic, but that is the probability that exactly one observation exceeds x. The case in which no observation exceeds x, of probability F(x)ⁿ, must be added: the distribution function is n F(x)ⁿ⁻¹(1 − F(x)) + F(x)ⁿ, which is Theorem 6.10 at j = n − 1.

**Note (addendum).** Mathematical completion: Requires $n \ge 2$ so $X _ {(n-1)}$ is defined. Complementing the addendum on the omitted $F(x)^{n}$ event: for *any* real distribution function $F$ (even with atoms/ties; David and Nagaraja (2003, Equation (2.1.2))), the event $\lbrace X _ {(n-1)} \le x\rbrace$ means at most one observation exceeds $x$, which decomposes into the $n + 1$ pairwise disjoint events $E _ {0} = \bigcap _ {i=1}^{n}\lbrace X _ {i} \le x\rbrace$ and $E _ {m} = \lbrace X _ {m} \gt x\rbrace \cap \bigcap _ {i \ne m}\lbrace X _ {i} \le x\rbrace$ ($m = 1, \dots, n$; disjoint because on $E _ {m}$ index $m$ is the unique index strictly exceeding $x$, while on $E _ {0}$ none exceeds $x$). Finite additivity and mutual independence therefore give $ℙ[X _ {(n-1)} \le x] = ℙ(E _ {0}) + \sum _ {m=1}^{n}ℙ(E _ {m}) = F(x)^{n} + nF(x)^{n-1}(1 - F(x))$.

**Note.** The preceding paragraph counts the possible positions of the single observation above the threshold. Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 619-621; proof lines 616-621; manuscript p. 142.

**Note (references).** (1) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L302-L325)
