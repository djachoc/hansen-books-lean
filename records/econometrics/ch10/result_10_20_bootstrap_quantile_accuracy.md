[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.20 bootstrap quantile accuracy)

**Depends on:** Definition (10.19 bootstrap t-ratio), hansen_2022_probabilitystatistics :: Theorem 9.13

**Regime.** Smooth-function studentized statistic with the stated Cornish–Fisher expansion and consistently estimated coefficients.

**Delivers.** Bootstrap quantiles approximate the exact quantiles to order n⁻¹ in probability.

**Statement.**
This shows that the bootstrap quantiles $q _ {\alpha}^{\ast}$ of the studentized t-ratio are within $O _ {p}\left(n^{-1}\right)$ of the exact quantiles $q _ {\alpha}$.

**Proof.**
Theorem 9.13 of *Probability and Statistics for Economists* showed that the Cornish-Fisher expansion for the quantile $q _ {\alpha}$ of a t-ratio $T$ in the smooth function model takes the form

$$
    q _ {\alpha}=z _ {\alpha}+n^{-1 / 2} p _ {11}\left(z _ {\alpha}\right)+O\left(n^{-1}\right)
$$

where $p _ {11}(x)$ is an even polynomial of order 2 with coefficients depending on the moments up to order 8. The bootstrap quantile $q _ {\alpha}^{\ast}$ has a similar Cornish-Fisher expansion

$$
    q _ {\alpha}^{\ast}=z _ {\alpha}+n^{-1 / 2} p _ {11}^{\ast}\left(z _ {\alpha}\right)+O _ {p}\left(n^{-1}\right)
$$

where $p _ {11}^{\ast}(x)$ is the same as $p _ {11}(x)$ except that the population moments are replaced by the corresponding sample moments. Sample moments are estimated at the rate $n^{-1 / 2}$. Thus we can replace $p _ {11}^{\ast}$ with $p _ {11}$ without affecting the order of this expansion:

$$
    q _ {\alpha}^{\ast}=z _ {\alpha}+n^{-1 / 2} p _ {11}\left(z _ {\alpha}\right)+O _ {p}\left(n^{-1}\right)=q _ {\alpha}+O _ {p}\left(n^{-1}\right) .
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.20 bootstrap quantile accuracy)`): Note first the companion-book theorem numbering: Hansen (2022, printed Theorem 9.11 and Theorem 9.13 of *Probability and Statistics for Economists*) correspond in the knowledge base to `hansen_2022_probabilitystatistics :: Theorem 9.12` (studentized smooth-function Edgeworth expansion) and `hansen_2022_probabilitystatistics :: Theorem 9.14` (Cornish–Fisher quantile expansion). Rigorous validity of both the population expansion $q _ \alpha = z _ \alpha + n^{-1/2} p _ {11}(z _ \alpha) + O(n^{-1})$ and its conditional bootstrap counterpart $q _ \alpha^\ast = z _ \alpha + n^{-1/2} p _ {11}^\ast(z _ \alpha) + O _ p(n^{-1})$ (Hall (1992, Theorem 5.1 and Theorem 5.2)) requires in the smooth function model $\widehat{\theta} = g(\bar{h})$ ($k = 1$): (i) i.i.d. observations with $𝔼[\Vert h(Y _ 1)\Vert^{l}] \lt \infty$ for a sufficiently large $l$ (Hall leaves $l$ unspecified), (ii) $g \in C^3$ (or $C^4$) near $\mu = 𝔼[h(Y _ 1)]$ with asymptotic variance $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$, and (iii) **Cramér's non-lattice condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ on the stacked moment vector $\widetilde{h}(Y _ 1)$ entering $\widehat{\theta}$ and $s(\widehat{\theta})$! Even though $F _ n$ itself is discrete, Singh (1981, Theorem 1.1) and Hall (1992, Theorem 5.1) prove via characteristic-function smoothing and lattice separation that when the *population* law of $\widetilde{h}(Y _ 1)$ satisfies Cramér's condition, the discrete jumps of $G _ n^\ast(x) = ℙ^\ast(T^\ast \le x)$ are uniformly $o _ p(n^{-1/2})$ (in fact $O _ p(n^{-1}){}$), yielding $\sup _ {x \in ℝ} \vert G _ n^\ast(x) - \Phi(x) - n^{-1/2}\widehat{p} _ 1(x)\phi(x)\vert = o _ p(n^{-1/2})$ and hence $q _ \alpha^\ast = z _ \alpha + n^{-1/2}p _ {11}^\ast(z _ \alpha) + o _ p(n^{-1/2})$ where $p _ {11}^\ast(z _ \alpha) = -\widehat{p} _ 1(z _ \alpha)$ replaces population moments up to order ${3}$ by sample moments; since $p _ {11}^\ast - p _ {11} = O _ p(n^{-1/2})$ by the delta method, **asymptotic pivotality** (cancellation of the parameter-free leading normal quantile $z _ \alpha$) gives $q _ \alpha^\ast - q _ \alpha = n^{-1/2}(p _ {11}^\ast(z _ \alpha) - p _ {11}(z _ \alpha)) + o _ p(n^{-1/2}) = o _ p(n^{-1/2})$ (and $O _ p(n^{-1})$ under 8th moments). Dropping Cramér's condition falsifies this accuracy: for i.i.d. Bernoulli($p$) data (Singh (1981, Theorem 1.2)), lattice jumps of height $\asymp n^{-1/2}$ make $\limsup _ {n \to \infty} n^{1/2}\sup _ x \vert G _ n^\ast(x) - G _ n(x)\vert \gt 0$ a.s., leaving $q _ \alpha^\ast - q _ \alpha = O _ p(n^{-1/2})$.

**Note.** The argument is in the running text on working-copy lines 1109–1125. Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1127-1127; proof lines 1109-1125; manuscript p. 285.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Singh, Kesar (1981): “On the asymptotic accuracy of Efron’s bootstrap,” *The Annals of Statistics*, 9, 1187-1195. · [DOI 10.1214/aos/1176345636](https://doi.org/10.1214/aos/1176345636)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L2169-L2313). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions.
