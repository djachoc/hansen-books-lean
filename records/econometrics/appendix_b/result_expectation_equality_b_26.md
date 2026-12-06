[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Expectation Equality B.26)

**Depends on:** none

**Regime.** non-negative scalar random variable X in R

**Delivers.** tail-integral representation E[X] = int_0^infty P[X > u] du

**Statement.**
**Expectation Equality**. If $X \in ℝ$ is a non-negative random variable then

$$
    𝔼[X]=\int _ {0}^{\infty} ℙ[X\gt u] d u . \qquad (\text{B.26})
$$

**Proof.**
**Proof of Expectation Equality (B.26)**. Let $F^{\ast}(u)=ℙ[X\gt u]=1-F(u)$ where $F(u)$ is the distribution function. By integration by parts

$$
    𝔼[X]=\int _ {0}^{\infty} u d F(u)=-\int _ {0}^{\infty} u d F^{\ast}(u)=-\left[u F^{\ast}(u)\right] _ {0}^{\infty}+\int _ {0}^{\infty} F^{\ast}(u) d u=\int _ {0}^{\infty} ℙ[X\gt u] d u
$$

as stated.

**Note (addendum).** Mathematical completion (rigorous Tonelli proof for arbitrary nonnegative $X$): Let $X : (\Omega, ℱ, ℙ) \to [0, \infty]$ be Borel measurable (`MeasureTheory.lintegral_eq_lintegral_meas_lt` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Result (9.11 expectation equality)` and Davidson (1994, Theorem 9.14)). The printed integration-by-parts argument implicitly assumes $𝔼[X] \lt \infty$ (if $𝔼[X] = \infty$, the boundary term $Mℙ[X \gt M]$ need not vanish as $M \to \infty$, e.g., $F^{\ast}(u) = u^{-1}$ on $[1, \infty)$ has $uF^{\ast}(u) \equiv 1 \not\to 0$; even when $𝔼[X] \lt \infty$, one must truncate to $[0, M]$ and use $0 \le Mℙ[X \gt M] \le 𝔼[X\mathbb{1}\lbrace X \gt M\rbrace] \to 0$ by dominated convergence). A clean measure-theoretic proof valid in $[0, \infty]$ without assuming $𝔼[X] \lt \infty$ writes $X(\omega) = \int _ {0}^{\infty} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace du$ for every $\omega \in \Omega$; since $(\omega, u) \mapsto \mathbb{1}\lbrace X(\omega) - u \gt 0\rbrace$ is $(ℱ \otimes ℬ((0, \infty)))$-measurable and nonnegative on the $\sigma$-finite product space $(\Omega \times (0, \infty), ℙ \otimes \lambda)$, Tonelli's theorem gives $𝔼[X] = \int _ {\Omega}(\int _ {0}^{\infty} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace du)\thinspace dℙ(\omega) = \int _ {0}^{\infty}(\int _ {\Omega} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace dℙ(\omega))\thinspace du = \int _ {0}^{\infty} ℙ[X \gt u]\thinspace du$ (and similarly $𝔼[X^{r}] = r\int _ {0}^{\infty} u^{r-1}ℙ[X \gt u]\thinspace du$ for every $r \gt 0$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 171-175; proof lines 514-520; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1276-L1283)
