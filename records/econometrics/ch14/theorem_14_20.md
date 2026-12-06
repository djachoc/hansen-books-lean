[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.20

**Depends on:** hansen_2022_probabilitystatistics :: Theorem A.3

**Regime.** deterministic scalar geometric series with &#124;beta&#124; < 1

**Delivers.** absolute convergence and sum identity sum\_{k=0}^infty beta^k = 1/(1 - beta)

**Statement.**
**Theorem 14.20** $\sum _ {k=0}^{\infty} \beta^{k}=\frac{1}{1-\beta}$ is absolutely convergent if ${\vert\beta\vert\lt1}$.

**Proof.**
The series converges by the ratio test (see Theorem A.3 of *Probability and Statistics for Economists*). To find the limit,

$$
    A=\sum _ {k=0}^{\infty} \beta^{k}=1+\sum _ {k=1}^{\infty} \beta^{k}=1+\beta \sum _ {k=0}^{\infty} \beta^{k}=1+\beta A .
$$

Solving, we find $A=1 /(1-\beta)$.

**Note (addendum).** Mathematical completion (concerns the AR(1) representation of `Theorem 14.21`; the book proof of Theorem 14.20 is complete): Make the exact hypotheses needed for the printed back-substitution limit $\alpha _ 1^{N+1}Y _ {t-(N+1)} \to 0$ explicit for Lean 4 formalization. By exact algebraic induction on $N \ge 0$, ANY sequence $(Y _ t) _ {t \in ℤ}$ satisfying (14.25) $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$ satisfies the finite identity $Y _ t = \alpha _ 0 \sum _ {k=0}^N \alpha _ 1^k + \sum _ {k=0}^N \alpha _ 1^k e _ {t-k} + \alpha _ 1^{N+1}Y _ {t-(N+1)}$. To conclude (14.27) $Y _ t = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$ under $\vert\alpha _ 1\vert \lt 1$, TWO hypotheses are implicitly used on p. 467: (1) Convergence of $\sum _ {k=0}^N \alpha _ 1^k e _ {t-k}$, which holds $ℙ$-a.s. and in $L^1$ when $(e _ t)$ is strictly stationary with $𝔼\vert e _ t\vert \lt \infty$ (`Theorem 14.3`, since $\sum _ {k=0}^\infty \vert\alpha _ 1\vert^k = (1 - \vert\alpha _ 1\vert)^{-1} \lt \infty$), or in $L^2$ when $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition (14.21 infinite-order moving average process)`). (2) Vanishing of the remainder $\alpha _ 1^{N+1}Y _ {t-(N+1)} \to 0$ as $N \to \infty$, which requires strict stationarity of $(Y _ t) _ {t \in ℤ}$ (giving $ℙ(\vert\alpha _ 1^{N+1}Y _ {t-N-1}\vert \gt \epsilon) = ℙ(\vert Y _ 0\vert \gt \epsilon \vert\alpha _ 1\vert^{-N-1}) \to 0$ in probability without any moment condition on $Y _ 0$, so $Y _ t$ equals (14.27) $ℙ$-a.s. once $\sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$ converges!) or uniform $L^1$-boundedness $\sup _ {s \le t} 𝔼\vert Y _ s\vert \lt \infty$ (giving $𝔼\vert\alpha _ 1^{N+1}Y _ {t-N-1}\vert \le \vert\alpha _ 1\vert^{N+1}\sup _ {s \le t}𝔼\vert Y _ s\vert \to 0$ in $L^1$ and $ℙ$-a.s. since $\sum _ {N=0}^\infty \vert\alpha _ 1\vert^{N+1}𝔼\vert Y _ {t-N-1}\vert \lt \infty$). Without stationarity or backward growth control on $Y _ {t-k}$, the representation (14.27) fails: for $\alpha _ 1 = 1/2$ and $e _ t \equiv 0$, $\alpha _ 0 = 0$, the deterministic path $Y _ t = 2^{-t}$ satisfies $Y _ t = \frac{1}{2}Y _ {t-1}$ for all $t \in ℤ$, yet $\alpha _ 1^{N+1}Y _ {t-N-1} = 2^{-t} \not\to 0$ and $Y _ t = 2^{-t} \ne 0$!

**Note.** Proved immediately after the theorem box in Section 14.22. Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 827-827; proof lines 829-835; manuscript p. 467.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/GeometricSeries.lean#L10-L17)
