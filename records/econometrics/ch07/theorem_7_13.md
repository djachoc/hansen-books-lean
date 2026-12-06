[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.13

**Depends on:** Assumption 7.2, Assumption 7.3, Assumption 7.4, Definition (7.16 Wald statistic), Theorem 7.9, Theorem 7.10, Theorem 5.3

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Convergence in distribution of the Wald statistic to chi-square with q degrees of freedom.

**Statement.**
**Theorem 7.13** Under Assumptions 7.2, 7.3 and 7.4, as $n \rightarrow \infty, W(\theta) \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Proof.**
The asymptotic distribution of $W(\theta)$ is simple to derive given Theorem 7.9 and Theorem 7.10. They show that $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } Z \sim \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)$ and $\widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$. It follows that

$$
    W(\theta)=\sqrt{n}(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\theta}^{-1} \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} Z^{\prime} 𝑽 _ {\theta}^{-1} Z
$$

a quadratic in the normal random vector $Z$. As shown in Theorem 5.3.5 the distribution of this quadratic form is $\chi _ {q}^{2}$, a chi-square random variable with $q$ degrees of freedom.

**Note (addendum).** Mathematical completion: Assume $1 \le q \le k$ and `Assumptions 7.2`, `7.3`, and `7.4` ($𝑽 _ {\theta} \in 𝒮 _ {++}^{q}$). By `Theorem 7.9` and `Theorem 7.10`, $Z _ {n} := \sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$ (for any of HC0–HC3). By Weyl's inequality, $\lambda _ {\min}(\widehat{𝑽} _ {\theta}) \xrightarrow{p} \lambda _ {\min}(𝑽 _ {\theta}) \gt 0$, so $E _ {n} := \lbrace\det\widehat{𝑽} _ {\theta} \gt 0\rbrace$ satisfies $ℙ(E _ {n}) \to 1$, and continuity of inversion on $\mathrm{GL} _ {q}(ℝ)$ (`Theorem 6.6`) gives $\widehat{𝑽} _ {\theta}^{-1} \xrightarrow{p} 𝑽 _ {\theta}^{-1} \gt 0$. Multivariate Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`; van der Vaart (1998, Theorem 2.7)) and `Theorem 6.7` applied to $(z, 𝑴) \mapsto z'𝑴z$ (plus $o _ {p}(1)$ off $E _ {n}$) yield $W(\theta) \xrightarrow{d} Z'𝑽 _ {\theta}^{-1}Z$, which has the $\chi _ {q}^{2}$ distribution by item 5 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.19`; Wald (1943)). Both $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ and $𝑽 _ {\theta} \gt 0$ are essential: if $\mathop{\mathrm{rank}}\nolimits(𝑽 _ {\theta}) = r \lt q$, even replacing $\widehat{𝑽} _ {\theta}^{-1}$ by the Moore–Penrose pseudoinverse $\widehat{𝑽} _ {\theta}^{+}$ fails to converge to $\chi _ {q}^{2}$ (converging to $\chi _ {r}^{2}$ only if $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\theta}) = r$ w.p.a. 1, Stewart (1969)).

**Note.** Section 7.16 writes the limiting quadratic form in a normal vector and identifies its distribution. The covariance estimate and the n-scaling in W are defined in (7.37). Section 7.16 Wald Statistic. Source passage: Ch_07/Ch_07.md, lines 1115-1115; proof lines 1107-1113; manuscript p. 184.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Stewart, G. W. (1969): “On the continuity of the generalized inverse,” *SIAM Journal on Applied Mathematics*, 17, 33-45. · [DOI 10.1137/0117004](https://doi.org/10.1137/0117004) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (4) Wald, Abraham. (1943): “Tests of statistical hypotheses concerning several parameters when the number of observations is large,” *Transactions of the American Mathematical Society*, 54, 426-482. · [DOI 10.1090/s0002-9947-1943-0012401-3](https://doi.org/10.1090/s0002-9947-1943-0012401-3)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L1877-L2005)
