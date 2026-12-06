[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.22 accuracy of the bootstrap Wald test)

**Depends on:** Procedure (10.22 bootstrap Wald test)

**Regime.** Vector restrictions and the stated conditions for an Edgeworth expansion for the refinement.

**Delivers.** Asymptotic size and higher-order accuracy for the Wald test.

**Statement.**
The asymptotic performance of the Wald test mimics that of the t-test. In general, the bootstrap Wald test is first-order correct (achieves the correct size asymptotically) and under conditions for which an Edgeworth expansion exists, has accuracy

$$
    ℙ\left[W\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right]=1-\alpha+o\left(n^{-1}\right)
$$

and thus achieves a refinement relative to the asymptotic Wald test.

**Proof.** Not proved in source.

**Note (printed slip).** The display prints $ℙ\left[W\gt q _ {1-\alpha}^{\ast} \mid ℍ _ {0}\right]=1-\alpha+o\left(n^{-1}\right)$. The test rejects when $W$ exceeds the $(1-\alpha)$ quantile and has size $\alpha$: read $\alpha+o\left(n^{-1}\right)$.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.22 accuracy of the bootstrap Wald test)`): Read the null rejection probability as $ℙ[W \gt q _ {1-\alpha}^\ast \mid ℍ _ 0] = \alpha + o(n^{-1})$ (fixing the printed $1 - \alpha$). Assume the multivariate smooth-function model $\widehat{\theta} = g(\bar{h}) \in ℝ^q$ (or OLS regression under `Assumption 7.2`–`Assumption 7.4` with $𝔼[\Vert X _ 1\Vert^{16}] \lt \infty$ and $𝔼[\vert e _ 1\vert^{16}] \lt \infty$ as in `Theorem 7.15`, which corresponds to $𝔼[\Vert h(Y _ 1)\Vert^8] \lt \infty$ for the quadratic regressors/cross-products in $h$), $g \in C^4$ near $\mu$ with full-rank Jacobian, $𝑽 _ \theta \gt 0$, $B = \infty$ (or $B _ n / n^2 \to \infty$), and **Cramér's condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ on the stacked vector $\widetilde{h}(Y _ 1)$ of first and second moments (Chandra and Ghosh (1979, Theorem 2); Hall (1992, Section 4.2.2)). Under $ℍ _ 0 : \theta = \theta _ 0$, the vector studentized root $U _ n = (n\widehat{𝑽} _ {\widehat{\theta}})^{-1/2}\sqrt{n}(\widehat{\theta} - \theta _ 0) \in ℝ^q$ admits a multivariate formal Edgeworth density expansion $\phi _ q(u)[1 + n^{-1/2} P _ 1(u) + n^{-1} P _ 2(u) + \dots]$ valid for symmetric convex Borel sets (Bhattacharya and Ghosh (1978, Theorem 2)), where $P _ 1(-u) = -P _ 1(u)$ is an *odd* degree-3 polynomial and $P _ 2(-u) = P _ 2(u)$ is an *even* degree-6 polynomial! Integrating over the origin-symmetric ball $B _ q(0, x^{1/2}) = \lbrace u \in ℝ^q : u'u \le x\rbrace$ ($x \gt 0$) kills every odd polynomial identically ($\int _ {\Vert u\Vert^2 \le x} P _ 1(u)\phi _ q(u)\thinspace du = 0$), yielding the $\chi _ q^2$ Edgeworth expansion in integer powers of $n^{-1}$: $ℙ(W \le x \mid ℍ _ 0) = F _ {\chi _ q^2}(x) + n^{-1} p _ W(x) f _ {\chi _ q^2}(x) + o(n^{-1})$ uniformly in $x \gt 0$ (Chandra and Ghosh (1979, Theorem 2)). By the multivariate analogue of Hall (1992, Theorem 5.1), the bootstrap Wald statistic $W^\ast = \Vert U _ n^\ast\Vert^2$ satisfies $ℙ^\ast(W^\ast \le x) = F _ {\chi _ q^2}(x) + n^{-1} p _ W^\ast(x) f _ {\chi _ q^2}(x) + o _ p(n^{-1})$ where $p _ W^\ast(x) - p _ W(x) = O _ p(n^{-1/2})$ replaces population cumulants up to fourth order by sample cumulants; inverting around the $\chi _ q^2$ quantile $c _ {1-\alpha} = F _ {\chi _ q^2}^{-1}(1 - \alpha)$ gives $q _ {1-\alpha} = c _ {1-\alpha} - n^{-1} p _ W(c _ {1-\alpha}) + o(n^{-1})$ and $q _ {1-\alpha}^\ast = c _ {1-\alpha} - n^{-1} p _ W^\ast(c _ {1-\alpha}) + o _ p(n^{-1})$, so $q _ {1-\alpha}^\ast - q _ {1-\alpha} = -n^{-1}(p _ W^\ast(c _ {1-\alpha}) - p _ W(c _ {1-\alpha})) + o _ p(n^{-1}) = o _ p(n^{-1})$; assuming in addition the tail bound $ℙ(\vert q _ {1-\alpha}^\ast - q _ {1-\alpha}\vert \gt n^{-1}\epsilon) = o(n^{-1})$ for every ${\epsilon \gt 0}$, `hansen_2022_probabilitystatistics :: Theorem 9.13` yields $ℙ(W \gt q _ {1-\alpha}^\ast \mid ℍ _ 0) = \alpha + o(n^{-1})$ ($O(n^{-3/2})$ or $O(n^{-2})$ by parity under 10th moments, vs $O(n^{-1})$ for the asymptotic $\chi _ q^2$ Wald test!).

**Note.** Section 10.22 Wald-Type Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1277-1283; manuscript p. 289.

**Note (references).** (1) Bhattacharya, Rabi N. and Jayanta K. Ghosh (1978): “On the validity of the formal Edgeworth expansion,” *The Annals of Statistics*, 6, 434-451. · [DOI 10.1214/aos/1176344134](https://doi.org/10.1214/aos/1176344134) (2) Chandra, Tapas K. and Jayanta K. Ghosh (1979): “Valid asymptotic expansions for the likelihood ratio statistic and other perturbed chi-square variables,” *Sankhyā, Series A*, 41, 22-47. · No DOI, ISBN or JSTOR identifier found. (3) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1270-L1310). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions.
