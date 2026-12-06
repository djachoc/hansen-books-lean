[Probability and Statistics: records](../README.md) / [`examples_ch15`](README.md)

### Example (15.7 positive-part MSE comparison)

**Depends on:** Definition (15.4 James-Stein estimator), Definition (15.7 positive-part James-Stein estimator), Theorem 15.3, Theorem 15.7

**Statement.**
To illustrate the improvement in MSE, Figure 15.2 plots the MSE of the unadjusted and positive-part James-Stein estimators for $K=4$ and $K=12$. For $K=4$ the positive-part estimator has meaningfully reduced MSE relative to the unadjusted estimator, especially for small values of $\lambda$. For $K=12$ the difference between the estimators is smaller.

*[Figure 15.2: image not reproduced; see manuscript p. 311.]*

Figure 15.2: MSE of Positive-Part James-Stein Estimator

**Note (addendum).** Mathematical completion: At $\lambda = 0$ ($\theta = 0$), `Theorem 15.3` and `Theorem 15.5` give $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}] = 2$, while only the $i = 0$ term survives in `Theorem 15.7` ($0^{0} = 1$), giving $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}^{+}] = 2 - 2KF _ {K}(K - 2) + KF _ {K+2}(K - 2) + (K - 2)F _ {K-2}(K - 2)$. For every $r \gt 0$ and $t \gt 0$, differentiating $f _ {r+2}(t)$ and applying $\frac{r}{t}f _ {r+2}(t) = f _ {r}(t)$ (`Result (15.9 noncentral chi-square density recurrence)` at $\lambda = 0$) gives $2f _ {r+2}^{\prime}(t) = f _ {r}(t) - f _ {r+2}(t)$; integrating over $(0, x]$ via `Theorem A.20` (since $\lim _ {t \downarrow 0}f _ {r+2}(t) = 0$) yields $F _ {r}(x) - F _ {r+2}(x) = 2f _ {r+2}(x)$. Substituting $F _ {K+2}(K - 2) = F _ {K}(K - 2) - 2f _ {K+2}(K - 2)$ and $F _ {K-2}(K - 2) = F _ {K}(K - 2) + 2f _ {K}(K - 2)$ together with $K f _ {K+2}(K - 2) = (K - 2)f _ {K}(K - 2)$ cancels all density terms identically, leaving $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}^{+}] = 2(1 - F _ {K}(K - 2)) = 2\thinspace ℙ[\chi^{2} _ {K} \gt K - 2]$. Thus in normalized units $\mathop{\mathrm{mse}}\nolimits/K$ at $\lambda = 0$, $K = 4$ drops from ${0.500}$ to $e^{-1} \approx 0.368$ (vertical gap ${0.132}$), whereas $K = 12$ drops from ${0.167}$ to ${\approx 0.103}$ (vertical gap ${0.064}$); the vertical gap $2F _ {K}(K - 2)/K \sim 1/K$ shrinks with $K$ because $(\chi^{2} _ {K} - K)/\sqrt{2K} \xrightarrow{d} \mathrm{N}(0, 1)$ implies $F _ {K}(K - 2) \to 1/2$, even though the relative risk reduction at $\lambda = 0$ approaches $50{\char"25}$ as $K \to \infty$.

**Note.** Figure 15.2 compares normalized MSE curves for K = 4 and K = 12. Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 252-252, 256-258; manuscript p. 310-311.
