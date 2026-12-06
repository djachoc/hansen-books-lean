[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Result (11.13 quantile equivariance)

**Depends on:** Definition 11.2, Definition (11.13 empirical quantile)

**Regime.** Univariate quantiles, with a nondecreasing transformation as stated in the text.

**Delivers.** Transformation rule for population and sample quantiles.

**Statement.**
A useful property of quantiles and sample quantiles is that they are **equivariant to monotone transformations**. Specifically, let $h(\cdot): ℝ \rightarrow ℝ$ be nondecreasing and set $W=h(Y)$. Let $q^{y}(\alpha)$ and $q^{w}(\alpha)$ be the quantile functions of $Y$ and $W$. The equivariance property is $q^{w}(\alpha)=h\left(q^{y}(\alpha)\right)$. That is, the quantiles of $W$ are the transformations of the quantiles of $Y$. For example, the $\alpha^{t h}$ quantile of $\log (X)$ is the log of the $\alpha^{t h}$ quantile of $X$.

**Proof.** Not proved in source.

**Note (addendum).** The statement claims population quantile equivariance qʷ(α) = h(qʸ(α)) for every nondecreasing h, whereas under Definition 11.2 equivariance requires h to be left-continuous (for example, continuous) as well as nondecreasing. For Y ∼ Uniform[0, 1] and h(y) = 𝟙{y ≥ 1/2}, the 0.5 quantile of W = h(Y) is qʷ(0.5) = 0 whereas h(qʸ(0.5)) = h(0.5) = 1.

**Note (addendum).** Mathematical completion (omitted proof of population and sample quantile equivariance): (1) *Population quantiles*: For $\alpha \in (0, 1)$, a nondecreasing map $h : ℝ \to ℝ$ satisfies $q^{h(Y)}(\alpha) = h(q^{Y}(\alpha))$ for all random variables $Y$ *if and only if* $h$ is **left-continuous** (cf. `hansen_2022_econometrics :: Result (24.4 monotone equivariance of conditional quantiles)`). *Necessity* (even for strictly increasing $h$): if nondecreasing $h$ fails left-continuity at $y _ {0}$, so $L := \lim _ {y \uparrow y _ {0}}h(y) \lt h(y _ {0})$ (for instance $h(y) = y + \mathbb{1}\lbrace y \ge y _ {0}\rbrace$, which is strictly increasing, or $h(y) = \mathbb{1}\lbrace y \ge y _ {0}\rbrace$), then for $Y \sim \mathop{\mathrm{Uniform}}\nolimits[y _ {0} - \alpha, y _ {0} + 1 - \alpha]$ we have $q^{y}(\alpha) = y _ {0}$ yet $F _ {W}(L) = ℙ[Y \lt y _ {0}] = \alpha$, forcing $q^{w}(\alpha) \le L \lt h(y _ {0}) = h(q^{y}(\alpha))$. *Sufficiency via Galois adjoint*: Assume $h$ is nondecreasing and left-continuous, and define $h^{\sharp}(w) := \sup\lbrace y \in ℝ : h(y) \le w\rbrace \in [-\infty, +\infty]$ ($\sup\emptyset = -\infty$). Left-continuity of $h$ ensures that whenever $h^{\sharp}(w) \in ℝ$ is finite, $h(h^{\sharp}(w)) \le w$, yielding the exact Galois equivalence $h(y) \le w \iff y \le h^{\sharp}(w)$ for all $y, w \in ℝ$. With $F _ {Y}(-\infty) := 0 \lt \alpha$ and $F _ {Y}(+\infty) := 1 \ge \alpha$, $F _ {W}(w) = ℙ[h(Y) \le w] = ℙ[Y \le h^{\sharp}(w)] = F _ {Y}(h^{\sharp}(w))$; chaining with van der Vaart (1998, Lemma 21.1) gives $q^{w}(\alpha) \le w \iff \alpha \le F _ {Y}(h^{\sharp}(w)) \iff q^{y}(\alpha) \le h^{\sharp}(w) \iff h(q^{y}(\alpha)) \le w$ for all $w \in ℝ$, proving $q^{w}(\alpha) = h(q^{y}(\alpha))$. (2) *Sample quantiles*: For the Type 1 order-statistic quantile of Theorem 11.6 ($\alpha \in (0, 1]$), $\widehat{q}^{w}(\alpha) = h(\widehat{q}^{y}(\alpha))$ holds for *every* nondecreasing $h$ without requiring left-continuity, because $Y _ {(1)} \le \dots \le Y _ {(n)} \implies h(Y _ {(1)}) \le \dots \le h(Y _ {(n)})$ gives $W _ {(j)} = h(Y _ {(j)})$ at $j = \lceil n\alpha \rceil$, whereas interpolated Types 2, 5, and 7 in `Definition (11.13 quantile estimator types)` preserve only affine increasing maps $h(y) = a + b y$ ($b \gt 0$). (3) For $h(x) = \log x$ defined on $(0, \infty)$, equivariance requires $ℙ[X \gt 0] = 1$, on which $\log$ is continuous and strictly increasing.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 938-938; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L431-L447). Also: [`result_11_13_quantile_equivariance_iff`](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L449-L533), [`result_11_13_quantile_equivariance_part1`](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L333-L411), [`result_11_13_quantile_equivariance_part2`](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L413-L429)
