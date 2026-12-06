[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.14 interquartile range)

**Depends on:** Definition 11.2, Definition (11.13 empirical quantile)

**Statement.**
For a random variable $X$ with quantile function $q _ {\alpha}$ we define the **interquartile range** as the difference between the 0.75 and 0.25 quantiles, $R=q _ {.75}-q _ {.25}$. A nonparametric estimator of $R$ is the sample interquartile range $\widehat{R}=\widehat{q} _ {.75}-\widehat{q} _ {.25}$.

**Note (addendum).** Mathematical completion: Both $R = q(0.75) - q(0.25) \ge 0$ and $\widehat{R} = \widehat{q}(0.75) - \widehat{q}(0.25) \ge 0$ exist finitely for every univariate distribution without any moment conditions. For i.i.d. $X _ {1}, \dots, X _ {n}$, if $F$ is strictly increasing across ${0.25}$ and ${0.75}$, Theorem 11.7 and Theorem 7.7 give $\widehat{R} \xrightarrow{p} R$; if $F$ is differentiable at $q _ {1} = q(0.25)$ and $q _ {2} = q(0.75)$ with $f(q _ {1}) \gt 0$ and $f(q _ {2}) \gt 0$, stacking the Bahadur linear representations of Theorem 11.9 (van der Vaart (1998, Corollary 21.5)) and applying Theorem 8.5 gives bivariate asymptotic normality of $\sqrt{n}(\widehat{q}(0.25) - q _ {1}, \widehat{q}(0.75) - q _ {2})^{\prime}$ with asymptotic covariance $\frac{\min(0.25, 0.75) - 0.25 \times 0.75}{f(q _ {1})f(q _ {2})} = \frac{1}{16 f(q _ {1})f(q _ {2})}$, whence Theorem 8.6 yields $\sqrt{n}(\widehat{R} - R) \xrightarrow{d} \mathrm{N}(0, \frac{3}{16 f(q _ {1})^{2}} + \frac{3}{16 f(q _ {2})^{2}} - \frac{1}{8 f(q _ {1})f(q _ {2})})$.

**Note.** Section 11.14 Robust Variance Estimation. Source passage: Ch_11/Ch_11.md, lines 1006-1006; manuscript p. 244.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
