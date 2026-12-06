[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.10

**Depends on:** Definition 6.1, Definition 6.12

**Regime.** i.i.d. observations with continuous distribution function F and density f for the density formula, no moment condition.

**Delivers.** Distribution function and density of the jth order statistic.

**Statement.**
**Theorem 6.10** If $X _ {i}$ are i.i.d with a continuous distribution $F(x)$ then the distribution of $X _ {(j)}$ is

$$
    ℙ\left[X _ {(j)} \leq x\right]=\sum _ {k=j}^{n}\binom{n}{k} F(x)^{k}(1-F(x))^{n-k} .
$$

The density of $X _ {(j)}$ is

$$
    f _ {(j)}(x)=\frac{n!}{(j-1)!(n-j)!} F(x)^{j-1}(1-F(x))^{n-j} f(x) .
$$

**Proof.**
Let $Y$ be the number of $X _ {i}$ less than or equal to $x$. Since $X _ {i}$ are i.i.d., $Y$ is a binomial random variable with $p=F(x)$. The event $\left\lbrace X _ {(j)} \leq x\right\rbrace$ is the same as the event $\lbrace Y \geq j\rbrace$; that is, at least $j$ of the $X _ {i}$ are less than or equal to $x$. Applying the binomial model

$$
    ℙ\left[X _ {(j)} \leq x\right]=ℙ[Y \geq j]=\sum _ {k=j}^{n}\binom{n}{k} F(x)^{k}(1-F(x))^{n-k}
$$

which is the stated distribution. The density is found by differentiation and a tedious collection of terms. See Casella and Berger (2002, Theorem 5.4.4) for a complete derivation.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $j \in \lbrace1, \dots, n\rbrace$, using the convention $0^{0} = 1$ whenever $F(x) \in \lbrace0, 1\rbrace$. Two hypothesis refinements and the complete Beta-integral / Lebesgue-FTC density derivation (replacing the deferral to Casella and Berger (2002, Theorem 5.4.4); cf. David and Nagaraja (2003, Section 2.1)) are needed: (1) *Arbitrary-*$F$ *CDF vs. absolutely continuous PDF*: The binomial-tail CDF formula $ℙ[X _ {(j)} \le x] = \sum _ {k=j}^{n}\binom{n}{k}F(x)^{k}(1 - F(x))^{n-k}$ holds for *every* real distribution function $F$ without assuming continuity of $F$, because $\lbrace X _ {(j)} \le x\rbrace = \lbrace\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \le x\rbrace \ge j\rbrace$ holds pointwise regardless of ties (van der Vaart (1998, Lemma 21.1)). By contrast, existence of the marginal Lebesgue density $f _ {(j)}(x)$ requires $F$ to be *absolutely continuous* on $ℝ$ with density $f$ ($F(x) = \int _ {-\infty}^{x}f(t)\thinspace dt$; mere continuity of $F$, such as the Cantor singular distribution in Bass (2024, Definition (absolutely continuous function)), gives zero tie probability $ℙ(\bigcup _ {i \ne k}\lbrace X _ {i} = X _ {k}\rbrace) = 0$ yet admits no density, whereas absolute continuity also yields the joint simplex density $n!\prod _ {i=1}^{n}f(x _ {i})\thinspace\mathbb{1}\lbrace x _ {1} \lt \dots \lt x _ {n}\rbrace$). (2) *Complete Beta-integral identity and density proof*: Define the polynomial $G _ {j}(u) = \sum _ {k=j}^{n}\binom{n}{k}u^{k}(1 - u)^{n-k}$ on $[0, 1]$. For $u \in (0, 1)$, differentiating via the product rule (noting the $k = n$ term $u^{n}$ contributes only $n u^{n-1}$ to the first sum) gives $G _ {j}^{\prime}(u) = \sum _ {k=j}^{n}\binom{n}{k}ku^{k-1}(1 - u)^{n-k} - \sum _ {k=j}^{n-1}\binom{n}{k}(n - k)u^{k}(1 - u)^{n-k-1}$. Using $\binom{n}{k}k = \frac{n!}{(k-1)!(n-k)!}$ and $\binom{n}{k}(n - k) = \frac{n!}{k!(n-k-1)!}$ and re-indexing the second sum by $m = k + 1$ ($m = j + 1, \dots, n$) produces the telescoping cancellation $G _ {j}^{\prime}(u)$ ${} = \sum _ {k=j}^{n}\frac{n!}{(k-1)!(n-k)!}u^{k-1}(1 - u)^{n-k} - \sum _ {m=j+1}^{n}\frac{n!}{(m-1)!(n-m)!}u^{m-1}(1 - u)^{n-m}$ ${} = n\binom{n-1}{j-1}u^{j-1}(1 - u)^{n-j}$ ${} = \frac{1}{B(j, n - j + 1)}u^{j-1}(1 - u)^{n-j}$ (`Definition (3.20 beta distribution and beta function)`). Since $G _ {j}(0) = 0$, integrating over $[0, u]$ gives the exact incomplete-Beta CDF identity $ℙ[X _ {(j)} \le x] = G _ {j}(F(x)) = n\binom{n-1}{j-1}\int _ {0}^{F(x)}t^{j-1}(1 - t)^{n-j}\thinspace dt$ for *all* $F$ (David and Nagaraja (2003, Equation (2.1.3))). When $F$ is absolutely continuous with $F^{\prime} = f$ Lebesgue-a.e. (Bass (2024, Theorem 14.16)), $G _ {j} \in C^{1}([0, 1])$ is Lipschitz with $\vert G _ {j}(b) - G _ {j}(a)\vert \le (\max _ {[0,1]}G _ {j}^{\prime})\vert b - a\vert$, so $F _ {(j)} = G _ {j} \circ F$ is absolutely continuous on every compact interval $[A, x]$ with chain-rule derivative $F _ {(j)}^{\prime}(t) = G _ {j}^{\prime}(F(t))f(t)$ a.e.; applying Bass (2024, Theorem 14.16) on $[A, x]$ and letting $A \to -\infty$ via Monotone Convergence (Bass (2024, Theorem 7.1)) proves $F _ {(j)}(x) = \int _ {-\infty}^{x}\frac{n!}{(j-1)!(n-j)!}F(t)^{j-1}(1 - F(t))^{n-j}f(t)\thinspace dt$ (for large-sample central order-statistic normality when $j _ {n}/n \to p \in (0, 1)$, see Theorem 11.9 and van der Vaart (1998, Corollary 21.5)).

**Note.** The proof refers to Casella and Berger (2002, Theorem 5.4.4) for the details of differentiating the CDF. Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 625-635; proof lines 639-645; manuscript p. 142.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Casella, George and Roger L. Berger (2002): *Statistical Inference*, Second Edition, Duxbury Press. · [Second-edition reprint DOI 10.1201/9781003456285](https://doi.org/10.1201/9781003456285) · [Print ISBN 0-534-24312-6](https://openlibrary.org/isbn/0534243126) (3) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L753-L771). Also: [`theorem_6_10_cdf`](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L175-L300), [`theorem_6_10_pdf`](../../../lean/Hansen_PSE/Ch06/OrderStatistics.lean#L599-L751)
