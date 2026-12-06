[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.15 undersmoothing bandwidth)

**Depends on:** Definition 17.3, Definition (17.9 sample reference bandwidth rules), Definition (17.10 plug-in bandwidth)

**Statement.**
A technical way to eliminate the bias term in Theorem 17.7 is by using an **under-smoothing** bandwidth. This is a bandwidth $h$ which converges to zero faster than the optimal rate $n^{-1 / 5}$, thus $n h^{5}=o(1)$. In practice this means that $h$ is smaller than the optimal bandwidth so the estimator $\widehat{f}(x)$ is AIMSE inefficient. An undersmoothing bandwidth can be obtained by setting $h=n^{-\alpha} h _ {r}$ where $h _ {r}$ is a reference or plug-in bandwidth and ${\alpha\gt0}$.

**Note (addendum).** Mathematical completion: In the construction $h = n^{-\alpha} h _ r$ with $h _ r \asymp n^{-1/5}$, the exponent $\alpha$ must satisfy the strict two-sided bound $0 \lt \alpha \lt \frac{4}{5}$ (not merely ${\alpha \gt 0}$) whenever consistency or asymptotic normality is required (cf. `hansen_2022_econometrics :: Definition (19.14 undersmoothing bandwidth)`): since $nh \asymp n^{1 - 1/5 - \alpha} = n^{4/5 - \alpha}$, choosing $\alpha \ge \frac{4}{5}$ violates $nh \to \infty$ ($n h = O(1)$ at $\alpha = \frac{4}{5}$ and $nh \to 0$ for $\alpha \gt \frac{4}{5}$), causing $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]$ in (17.7) to fail to vanish and invalidating `Theorem 17.6` and `Theorem 17.8`.

**Note.** Section 17.15 Undersmoothing. Source passage: Ch_17/Ch_17.md, lines 578-578; manuscript p. 352.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
