[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.3

**Depends on:** Assumption 7.2, Theorem 7.1, Theorem 7.2, Definition (7.2 OLS sample moments), Theorem 5.2

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.2.

**Delivers.** Convergence in distribution of the centered, square-root-n scaled OLS estimator to a multivariate normal law with sandwich covariance.

**Statement.**
**Theorem 7.3 Asymptotic Normality of Least Squares Estimator**

Under Assumption 7.2, as $n \rightarrow \infty$

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right], \Omega=𝔼\left[X X^{\prime} e^{2}\right]$, and

$$
    𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} . \qquad (7.8)
$$

**Referenced equations:**

$$
    \widehat{\beta}-\beta=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X e} \qquad (7.3)
$$

$$
    \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} \qquad (7.1)
$$

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) \qquad (7.7)
$$

**Proof.**
The derivation starts by writing the estimator as a function of sample moments. One of the moments must be written as a sum of zero-mean random vectors and normalized so that the central limit theorem can be applied. The steps are as follows.

Take equation (7.3) and multiply it by $\sqrt{n}$. This yields the expression

$$
    \sqrt{n}(\widehat{\beta}-\beta)=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i}\right) . \qquad (7.5)
$$

This shows that the normalized and centered estimator $\sqrt{n}(\widehat{\beta}-\beta)$ is a function of the sample average $n^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ and the normalized sample average $n^{-1 / 2} \sum _ {i=1}^{n} X _ {i} e _ {i}$.

Putting together (7.1), (7.5), and (7.7),

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} 𝑸 _ {X X}^{-1} \mathrm{\nobreakspace N}(0, \Omega)=\mathrm{N}\left(0, 𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}\right)
$$

as $n \rightarrow \infty$. The final equality follows from the property that linear combinations of normal vectors are also normal (Theorem 5.2).

We have derived the asymptotic normal approximation to the distribution of the least squares estimator.

**Note (addendum).** Mathematical completion: Complete derivation of (7.8): Under `Assumption 7.2` (which implies `Assumption 7.1`), `Theorem 7.1` gives $\widehat{𝑸} _ {XX}^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$ and $ℙ(E _ {n}) \to 1$ where $E _ {n} := \lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$, while `Theorem 7.2` gives $S _ {n} := n^{-1/2}\sum _ {i=1}^{n} X _ {i}e _ {i} \xrightarrow{d} Z \sim \mathrm{N}(0, \Omega)$. On $\Omega$, decompose $\sqrt{n}(\widehat{\beta} - \beta) = \widehat{𝑸} _ {XX}^{-1}S _ {n} + R _ {n}$ where $R _ {n} := (\sqrt{n}(\widehat{\beta} - \beta) - \widehat{𝑸} _ {XX}^{-1}S _ {n})\mathbb{1} _ {E _ {n}^{c}}$ satisfies $ℙ(R _ {n} \ne 0) \le ℙ(E _ {n}^{c}) \to 0$, so $R _ {n} = o _ {p}(1)$. Because $\widehat{𝑸} _ {XX}^{-1}$ and $S _ {n}$ are dependent functions of the same sample, passing from marginal limits to the product uses multivariate Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`; van der Vaart (1998, Theorem 2.7) and van der Vaart (1998, Lemma 2.8)): since $𝑸 _ {X X}^{-1}$ is deterministic, $(\mathop{\mathrm{vec}}\nolimits(\widehat{𝑸} _ {XX}^{-1}), S _ {n}, R _ {n}) \xrightarrow{d} (\mathop{\mathrm{vec}}\nolimits(𝑸 _ {XX}^{-1}), Z, 0)$, and `Theorem 6.7` applied to $(𝑩, s, r) \mapsto 𝑩s + r$ together with `Theorem 5.2` yields $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} 𝑸 _ {XX}^{-1}Z \sim \mathrm{N}(0, 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1})$, whence $\widehat{\beta} - \beta = O _ {p}(n^{-1/2})$ (`Definition (6.7 big O in probability)`). Note that the same proof holds under i.i.d. sampling with $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, and that $𝑽 _ {\beta} \gt 0$ is nondegenerate if and only if ${\Omega \gt 0}$ (Horn and Johnson (2012, Theorem 4.5.8)). Under clustered sampling (`Assumption 4.4`) with $G$ independent clusters of sizes $n _ {g}$ ($\sum _ {g=1}^{G} n _ {g} = n$), Hansen and Lee (2019, Assumption 2), Hansen and Lee (2019, Theorem 2), and Hansen and Lee (2019, Theorem 9) prove that if $(\sum _ {g=1}^{G} n _ {g}^{r})^{2/r}/n \le C \lt \infty$ and $\max _ {1 \le g \le G} n _ {g}^{2}/n \to 0$ for some $2 \le r \le s \lt \infty$ with uniformly bounded ${2}s$-th moments (and identical marginals or $r \lt s$), $\lambda _ {\min}(𝑸 _ {XX,n}) \ge c _ {0} \gt 0$, and $\lambda _ {\min}(\Omega _ {n}) \ge \lambda _ {0} \gt 0$ for $\Omega _ {n} = n^{-1}\sum _ {g=1}^{G}𝔼[𝑿 _ {g}'𝒆 _ {g}𝒆 _ {g}'𝑿 _ {g}]$, then $𝑽 _ {n}^{-1/2}\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$ with $𝑽 _ {n} = 𝑸 _ {XX,n}^{-1}\Omega _ {n}𝑸 _ {XX,n}^{-1}$ even when components of $\widehat{\beta}$ converge at heterogeneous rates between $G^{-1/2}$ and $n^{-1/2}$.

**Note.** The argument rescales the normal equations, combines the weak-law and CLT limits, then applies a linear transformation to the Gaussian limit. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 191-203; proof lines 112-120, 181-189; manuscript p. 166.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L776-L992)
