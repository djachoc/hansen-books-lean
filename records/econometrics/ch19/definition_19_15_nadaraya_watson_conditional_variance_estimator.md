[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.15 Nadaraya-Watson conditional variance estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.11 nonparametric residuals and leave-one-out prediction errors)

**Statement.**
Since $\sigma^{2}(x)$ is the CEF of $e^{2}$ given $X$ it can be estimated by nonparametric regression. For example, the ideal NW estimator (if $e$ were observed) is

$$
    \bar{\sigma}^{2}(x)=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) e _ {i}^{2}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} .
$$

Since the errors $e$ are not observed, we need to replace them with an estimator. A simple choice are the residuals $\widehat{e} _ {i}=Y _ {i}-\widehat{m}\left(X _ {i}\right)$. A better choice are the leave-one-out prediction errors $\widetilde{e} _ {i}=Y _ {i}-\widehat{m} _ {-i}\left(X _ {i}\right)$. The latter are recommended for variance estimation as they are not subject to overfitting. With this substitution the NW estimator of the conditional variance is

$$
    \widehat{\sigma}^{2}(x)=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) \widetilde{e} _ {i}^{2}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.17)
$$

**Note (addendum).** Mathematical completion: Repairing $\widehat{m} _ {-i}(X _ {i})$ to $\widetilde{m} _ {-i}(X _ {i})$ in the prose definition of $\widetilde{e} _ {i}$, formula (19.17) is well-defined and satisfies $\widehat{\sigma}^{2}(x) \ge 0$ deterministically whenever $\sum _ {i=1}^{n} K((X _ {i} - x)/h) \gt 0$ and each $\widetilde{m} _ {-i}(X _ {i})$ is finite. Let $h _ {1}$ denote the first-step bandwidth used to form $\widetilde{m} _ {-i}$ and $h _ {2}$ the second-step bandwidth in (19.17). To see why Fan and Yao (1998, Theorem 1) obtain first-order asymptotic equivalence $\sqrt{n h _ {2}}(\widehat{\sigma}^{2}(x) - \bar{\sigma}^{2}(x)) \xrightarrow{p} 0$ with the infeasible estimator $\bar{\sigma}^{2}(x)$: write $\widetilde{e} _ {i} = e _ {i} + \Delta _ {i}$ with $\Delta _ {i} := m(X _ {i}) - \widetilde{m} _ {-i}(X _ {i})$, so $\widetilde{e} _ {i}^{2} - e _ {i}^{2} = 2e _ {i}\Delta _ {i} + \Delta _ {i}^{2}$ and $\widehat{\sigma}^{2}(x) - \bar{\sigma}^{2}(x) = \widehat{f} _ {h _ {2}}(x)^{-1}\bigl(2(n h _ {2})^{-1}\sum _ {i=1}^{n} K((X _ {i} - x)/h _ {2})e _ {i}\Delta _ {i} + (n h _ {2})^{-1}\sum _ {i=1}^{n} K((X _ {i} - x)/h _ {2})\Delta _ {i}^{2}\bigr)$. Under $C^{2}$ smoothness, $f \gt 0$ on a neighborhood $𝒩$ of $x$, and $\sup _ {v \in 𝒩}𝔼[e^{4} \mid X = v] \lt \infty$, uniform local convergence gives $\max _ {X _ {i} \in 𝒩}\vert\Delta _ {i}\vert = O _ {p}(h _ {1}^{2} + (\log n / (n h _ {1}))^{1/2})$ (`Li and Racine (2007, Theorem 2.6 and Theorem 2.11)`), so the quadratic error $\Delta _ {i}^{2}$ contributes $O _ {p}(h _ {1}^{4} + (\log n)/(n h _ {1}))$, while the linear cross-term averages mean-zero noise $e _ {i}$ against $\Delta _ {i}$ and achieves smaller order $O _ {p}((n h _ {2})^{-1/2}(h _ {1}^{2} + (n h _ {1})^{-1/2})) = o _ {p}((n h _ {2})^{-1/2})$ whenever $h _ {1} \to 0$ and $n h _ {1} \to \infty$; hence $\sqrt{n h _ {2}}(\widehat{\sigma}^{2}(x) - \bar{\sigma}^{2}(x)) = o _ {p}(1)$ provided $n h _ {2}(h _ {1}^{4} + (\log n)/(n h _ {1}))^{2} \to 0$ (which holds automatically when $h _ {1} \asymp n^{-1/5}$ and $h _ {2} \asymp n^{-1/5}$, since $n^{-1/5}(n^{-4/5})^{2}\cdot n = n^{-4/5} \to 0$!).

**Note.** The bandwidth for $\widehat{\sigma}^2(x)$ may be selected separately from that for $\widehat{m}(x)$ using ROT or cross-validation on $\widetilde{e} _ i^2$. Nadaraya-Watson guarantees $\widehat{\sigma}^2(x) \geq 0$, and Fan and Yao (1998) show that $\widehat{\sigma}^2(x)$ shares the asymptotic distribution of the infeasible estimator $\bar{\sigma}^2(x)$. Section 19.15 Conditional Variance Estimation. Source passage: Ch_19/Ch_19.md, lines 620-630; manuscript p. 689-690.

**Note (references).** (1) Fan, Jianqing and Qiwei Yao (1998): “Efficient estimation of conditional variance functions in stochastic regression,” *Biometrika*, 85, 645-660. · [DOI 10.1093/biomet/85.3.645](https://doi.org/10.1093/biomet/85.3.645) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)
