[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.8

**Depends on:** Definition (17.15 undersmoothing bandwidth), Theorem 17.7

**Regime.** i.i.d. observations, locally continuous second derivative, nh tending to infinity and nh⁵ tending to zero, with the kernel assumptions of Theorem 17.7. inherited: Theorem 17.7.

**Delivers.** Pointwise asymptotic normality centered at f(x) with variance f(x)R_K at the √(nh) scale.

**Statement.**
**Theorem 17.8** If $f^{\prime \prime}(x)$ is continuous in $𝒩$, then as $n h \rightarrow \infty$ such that $n h^{5}=o(1)$

$$
    \sqrt{n h}(\widehat{f}(x)-f(x)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, f(x) R _ {K}\right) .
$$

**Proof.**
With a smaller bandwidth the estimator has reduced bias and increased variance. Consequently the bias is asymptotically negligible.

**Note (addendum).** Mathematical completion: Assumes i.i.d. observations $X _ 1, \dots, X _ n$ with density $f$ twice continuously differentiable in an open neighborhood $𝒩$ of $x$, a second-order kernel $K$ satisfying `Definition 17.1` (unit variance `Definition 17.2` is not needed here since any finite $\mu _ 2(K) = \int _ {-\infty}^\infty u^2 K(u)\thinspace du$ vanishes under $n h^5 = o(1){}$), and either `Condition (17.16 bounded kernel support)`, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ (cf. Li and Racine (2007, Theorem 1.3) and companion `hansen_2022_econometrics :: Theorem 19.10`). Because $n h^5 = o(1)$ is equivalent to $h = o(n^{-1/5})$ (hence $h = O(n^{-1/5})$ and $h \to 0$), `Theorem 17.7` (with unnormalized bias $\frac{1}{2}\mu _ 2(K)f''(x)h^2$ from `Definition 17.2`) gives $\sqrt{nh}\bigl(\widehat{f}(x) - f(x) - \frac{1}{2}\mu _ 2(K)f''(x)h^2\bigr) \xrightarrow{d} \mathrm{N}(0, f(x)R _ K)$, while $\bigl\vert\sqrt{nh}\cdot\frac{1}{2}\mu _ 2(K)f''(x)h^2\bigr\vert = \frac{1}{2}\mu _ 2(K)\vert f''(x)\vert(n h^5)^{1/2} \to 0$; adding this deterministic $o(1)$ term via `Theorem 8.7` (Slutsky's theorem) yields $\sqrt{nh}(\widehat{f}(x) - f(x)) \xrightarrow{d} \mathrm{N}(0, f(x)R _ K)$. When $f(x) \gt 0$, combining this limit with ratio consistency $nh\widehat{V} _ {\widehat{f}}(x) \xrightarrow{p} f(x)R _ K$ from `Definition (17.6 kernel variance estimators and standard errors)` and part 3 of `Theorem 8.7` justifies the studentized asymptotic $t$-ratio $\frac{\widehat{f}(x) - f(x)}{\widehat{V} _ {\widehat{f}}(x)^{1/2}} \xrightarrow{d} \mathrm{N}(0, 1)$ (for an alternative achieving valid centering at the IMSE-optimal rate $h \asymp n^{-1/5}$ via explicit bias estimation and studentization of the bias estimator's variance, see robust bias-corrected inference in Calonico, Cattaneo, and Farrell (2018)).

**Note.** The paragraph immediately before the theorem explains why undersmoothing makes bias negligible relative to the standard deviation. The neighborhood and kernel roughness have the meanings used in Theorem 17.7. Section 17.15 Undersmoothing. Source passage: Ch_17/Ch_17.md, lines 582-586; proof lines 580-580; manuscript p. 352.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, and Max H. Farrell (2018): “On the effect of bias estimation on coverage accuracy in nonparametric inference,” *Journal of the American Statistical Association*, 113, 767-779. · [DOI 10.1080/01621459.2017.1285776](https://doi.org/10.1080/01621459.2017.1285776) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1176-L1249). Also: [`theorem_17_8_unnormalized`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L601-L758), [`theorem_17_8_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1312-L1332), [`theorem_17_8`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L369-L439)
