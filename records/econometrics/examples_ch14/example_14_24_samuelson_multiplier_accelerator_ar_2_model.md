[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.24 Samuelson multiplier-accelerator AR(2) model)

**Depends on:** Definition (14.24 AR(2) process and companion VAR(1) form), Theorem 14.22

**Statement.**
As a motivating example consider the multiplier-accelerator model of Samuelson (1939). It might be a bit dated as a model but it is simple so hopefully makes the point. Aggregate output (in an economy with no trade) is defined as $Y _ {t}=\mathit{Consumption} _ {t}+\mathit{Investment} _ {t}+\mathit{Gov} _ {t}$. Suppose that individuals make their consumption decisions on the previous period's income $\mathit{Consumption} _ {t}=b Y _ {t-1}$, firms make their investment decisions on the change in consumption $\mathit{Investment} _ {t}=d \Delta C _ {t}$, and government spending is random $\mathit{Gov} _ {t}=a+e _ {t}$. Then aggregate output follows

$$
    Y _ {t}=a+b(1+d) Y _ {t-1}-b d Y _ {t-2}+e _ {t} \qquad (14.32)
$$

which is an AR(2) process.

Take the Samuelson multiplier-accelerator model (14.32). You can calculate that (14.35)-(14.37) are satisfied (and thus the process is strictly stationary) if $0 \leq b\lt1$ and $0 \leq d \leq 1$, which are reasonable restrictions on the model parameters. The most important restriction is $b\lt1$, which in the language of old-school macroeconomics is that the marginal propensity to consume out of income is less than one.

Again, take the Samuelson multiplier-accelerator model (14.32). You can calculate that if $b \geq 0$, the model has real eigenvalues iff $b \geq 4 d /(1+d)^{2}$, which holds for $b$ large and $d$ small, which are "stable" parameterizations. On the other hand, the model has complex eigenvalues (and thus oscillations) for sufficiently small $b$ and large $d$.

**Referenced equations:**

$$
    \begin{aligned}
    \alpha _ {1}+\alpha _ {2} & \lt1  \qquad (14.35)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2}-\alpha _ {1} & \lt1  \qquad (14.36)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2} & \gt-1 . \qquad (14.37)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Verify both parameter-region claims algebraically for (14.32), where $\alpha _ 1 = b(1 + d)$ and $\alpha _ 2 = -bd$: (1) *Stationarity triangle (14.35)–(14.37)*: Assume $0 \le b \lt 1$ and $0 \le d \le 1$. Then (14.35) $\alpha _ 1 + \alpha _ 2 = b(1 + d) - bd = b \lt 1$; (14.36) $\alpha _ 2 - \alpha _ 1 = -bd - b(1 + d) = -b(1 + 2d) \le 0 \lt 1$ (since $b \ge 0, d \ge 0$); and (14.37) $\alpha _ 2 = -bd \ge -b \gt -1$ (since $0 \le d \le 1 \implies bd \le b \lt 1$). In fact, for $b \ge 0$ and $d \ge 0$, (14.35)–(14.37) hold iff $b \lt 1$ and $bd \lt 1$ (so $d \gt 1$ is also stationary provided $bd \lt 1$!). Under `Theorem 14.22`, strict stationarity additionally requires $(e _ t) _ {t \in ℤ}$ to be strictly stationary with $𝔼\vert e _ t\vert \lt \infty$. (2) *Real vs complex eigenvalues*: The characteristic polynomial of the companion matrix is $\lambda^2 - b(1 + d)\lambda + bd = 0$, with discriminant $\Delta := b^2(1 + d)^2 - 4bd = b[b(1 + d)^2 - 4d]$. Note the boundary corner case $b = 0$: at $b = 0$ and $d \gt 0$, $\Delta = 0 \ge 0$ gives the repeated real eigenvalue $\lambda = 0$ even though $b = 0 \lt \frac{4d}{(1 + d)^2}$! Thus the exact equivalence is: for $b \gt 0$ (and $d \ge -1$), $𝑨$ has real eigenvalues (${\Delta \ge 0}$) iff $b \ge \frac{4d}{(1 + d)^2}$ (and strictly complex conjugate eigenvalues iff $0 \lt b \lt \frac{4d}{(1 + d)^2}$, which requires $d \gt 0$), while $b = 0$ trivially yields real eigenvalue $\lambda = 0$.

**Note.** Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 990-996, 1064-1064, 1068-1068; manuscript p. 471-473.

**Note (references).** (1) Samuelson, Paul A. (1939): “Interactions between the multiplier analysis and the principle of acceleration,” *Review of Economic Statistics*, 21, 75-78. · [DOI 10.2307/1927758](https://doi.org/10.2307/1927758)
