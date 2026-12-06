[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.15

**Depends on:** Definition (10.19 percentile-t interval), Result (10.20 bootstrap quantile accuracy), hansen_2022_probabilitystatistics :: Theorem 9.11, hansen_2022_probabilitystatistics :: Theorem 9.12, hansen_2022_probabilitystatistics :: Theorem 9.13

**Regime.** i.i.d. smooth-function model and expansion conditions; inherited: Theorem 9.11 of the companion volume.

**Delivers.** Percentile-t coverage error of order n⁻¹.

**Statement.**
**Theorem 10.15** Under the assumptions of Theorem 9.11 of *Probability and Statistics for Economists*, $ℙ\left[\theta \in C^{\mathrm{pt}}\right]=1-\alpha+O\left(n^{-1}\right)$.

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

This shows that the bootstrap quantiles $q _ {\alpha}^{\ast}$ of the studentized t-ratio are within $O _ {p}\left(n^{-1}\right)$ of the exact quantiles $q _ {\alpha}$.

By the Edgeworth expansion Delta method (Theorem 9.12 of *Probability and Statistics for Economists*), $T$ and $T+\left(q _ {\alpha}-q _ {\alpha}^{\ast}\right)=T+O _ {p}\left(n^{-1}\right)$ have the same Edgeworth expansion to order $O\left(n^{-1}\right)$. Thus

$$
    \begin{aligned}
    ℙ\left[T \leq q _ {\alpha}^{\ast}\right] & =ℙ\left[T+\left(q _ {\alpha}-q _ {\alpha}^{\ast}\right) \leq q _ {\alpha}\right] \cr
    & =ℙ\left[T \leq q _ {\alpha}\right]+O\left(n^{-1}\right) \cr
    & =\alpha+O\left(n^{-1}\right) .
    \end{aligned}
$$

Thus the coverage of the percentile-t interval is

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{pt}}\right] & =ℙ\left[q _ {\alpha / 2}^{\ast} \leq T \leq q _ {1-\alpha / 2}^{\ast}\right] \cr
    & =ℙ\left[q _ {\alpha / 2} \leq T \leq q _ {1-\alpha / 2}\right]+O\left(n^{-1}\right) \cr
    & =1-\alpha+O\left(n^{-1}\right) .
    \end{aligned}
$$

This is an improved rate of convergence relative to the one-sided asymptotic confidence interval.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.15`): Map the companion-book citations in Hansen (2022, printed Theorem 9.11, Theorem 9.12, and Theorem 9.13 of *Probability and Statistics for Economists*) to `hansen_2022_probabilitystatistics :: Theorem 9.12`, `hansen_2022_probabilitystatistics :: Theorem 9.13`, and `hansen_2022_probabilitystatistics :: Theorem 9.14` respectively, and adjoin **Cramér's condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ on the stacked moment vector $\widetilde{h}(Y _ 1)$ (entering both $\widehat{\theta} = g(\bar{h})$ and $\widehat{\Sigma}$) together with $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$, $g \in C^3$ near $\mu$, and $B = \infty$ (or $B _ n / n \to \infty$). Crucially, applying `hansen_2022_probabilitystatistics :: Theorem 9.13` (Edgeworth delta method at rate $a _ n = n^{1/2}$) to $ℙ(T - \Delta _ n \le q _ \alpha)$ with $\Delta _ n = q _ \alpha^\ast - q _ \alpha$ requires not merely $\Delta _ n = o _ p(n^{-1/2})$, but the **moderate-deviation tail bound $ℙ(\vert\Delta _ n\vert \gt n^{-1/2}\epsilon) = o(n^{-1/2})$ for every ${\epsilon \gt 0}$** (Hall (1992, Section 2.7))! Under $𝔼[\Vert h(Y _ 1)\Vert^{l}] \lt \infty$ for a sufficiently large $l$ (Hall leaves $l$ unspecified) and Cramér's condition, Hall (1992, Theorem 5.2) gives $ℙ(n^{1/2}\vert q _ \alpha^\ast - q _ \alpha\vert \gt \epsilon) = o(n^{-1/2})$, yielding $ℙ(T \le q _ \alpha^\ast) = ℙ(T \le q _ \alpha) + o(n^{-1/2}) = \alpha + o(n^{-1/2})$. Moreover, when $𝔼[\Vert h(Y _ 1)\Vert^{l}] \lt \infty$ for a sufficiently large $l$ and $g \in C^4$ near $\mu$, Hall (1992, Proposition 3.1 and eq. 3.40) sharpens $o(n^{-1/2})$ to the exact $O(n^{-1})$ expansion $ℙ(T \le q _ \alpha^\ast) = \alpha - n^{-1} a _ \alpha z _ \alpha \phi(z _ \alpha) + O(n^{-3/2})$ where $a _ \alpha = \lim _ {n \to \infty} \mathop{\mathrm{cov}}\nolimits(T, n^{1/2}(p _ {11}^\ast(z _ \alpha) - p _ {11}(z _ \alpha)))$ (for a scalar mean with skewness $\gamma$ and excess kurtosis $\kappa$, $a _ \alpha = \frac{1}{6}(\kappa - \frac{3}{2}\gamma^2)(2z _ \alpha^2 + 1)$, proving that one-sided $\text{percentile-}t$ error is genuinely $O(n^{-1})$ rather than $o(n^{-1}){}$).

**Note.** Section 10.20 derives the quantile and coverage expansions immediately before the theorem. The intermediate quantile comparison is also recorded separately. Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1151-1151; proof lines 1109-1149; manuscript p. 286.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L2368-L2477). Proved: the coverage, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions. Also: [`theorem_10_15`](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1866-L1931)
