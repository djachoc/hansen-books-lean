[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.27

**Depends on:** Definition (14.25 AR(p) process and companion matrix), Definition (14.29 identification from autocorrelation function), Definition (14.29 AR(p) linear projection form)

**Regime.** stationary AR(p) model (14.38) with MDS/projection error variance 0 < sigma^2 < infty

**Delivers.** positive definiteness Q = E[X_t X_t'] > 0 and uniqueness/identification of alpha

**Statement.**
**Theorem 14.27** In the AR(p) model (14.38), if $0\lt\sigma^{2}\lt\infty$ then $𝑸\gt0$ and $\alpha$ is unique and identified.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
If $𝑸$ is singular then there is some $\gamma$ such that $\gamma^{\prime} 𝑸 \gamma=0$. We can normalize $\gamma$ to have a unit coefficient on $Y _ {t-1}$ (or the first non-zero coefficient other than the intercept). We then have that $𝔼\left[\left(Y _ {t-1}-\left(1, Y _ {t-2}, \ldots, Y _ {t-p}\right)^{\prime} \phi\right)^{2}\right]=0$ for some $\phi$, or equivalently $𝔼\left[\left(Y _ {t}-\left(1, Y _ {t-1}, \ldots, Y _ {t-p+1}\right)^{\prime} \phi\right)^{2}\right]=$ 0 . Setting $\beta=\left(\phi^{\prime}, 0\right)^{\prime}$ this implies $𝔼\left[\left(Y _ {t}-\beta^{\prime} X _ {t}\right)^{2}\right]=0$. Since $\alpha$ is the best linear predictor we must have $\beta=\alpha$. This implies $\sigma^{2}=𝔼\left[\left(Y _ {t}-\alpha^{\prime} X _ {t}\right)^{2}\right]=0$. This contradicts the assumption $\sigma^{2}\gt0$. We conclude that $𝑸$ is not singular.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.27): The printed proof on p. 505 is valid once its step $\text{"}\beta = \alpha$" (which presumes uniqueness) is replaced by $\sigma^{2} = \min _ {𝒃}𝔼[(Y _ t - 𝒃^{\prime}X _ t)^{2}] \le 𝔼[(Y _ t - \beta^{\prime}X _ t)^{2}] = 0$. Here is an alternative proof valid for ALL covariance-stationary processes with $\sigma^2 := 𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])^2] \gt 0$ (Brockwell and Davis (1991, Proposition 5.1.1); note that the theorem's hypothesis "non-deterministic" means $\sigma^2 \gt 0$, i.e., *not purely deterministic*, since if $\sigma^2 = 0$, e.g. `Example (14.16 oscillatory deterministic component)` $\mu _ t = -\mu _ {t-1}$, then $Y _ {t-1} + Y _ {t-2} = 0$ makes $𝑸$ singular for $p \ge 2$, whereas adding a purely deterministic component $\mu _ t \perp (e _ s)$ to a process with $\sigma^2 \gt 0$ only *increases* $𝑸$ in Loewner order!). *Complete proof*: Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`) and not purely deterministic, so the Wold innovation $u _ s := Y _ s - 𝒫 _ {s-1}[Y _ s]$ satisfies $\sigma^2 := 𝔼[u _ s^2] \gt 0$ (`Theorem 14.16`). Clearly $𝑸 = 𝔼[X _ t X _ t']$ is symmetric positive semidefinite ($c'𝑸c = 𝔼[(c'X _ t)^2] \ge 0$). Suppose for contradiction that $c = (c _ 0, c _ 1, \dots, c _ p)' \in ℝ^{p+1} \setminus \lbrace0\rbrace$ satisfies $c'𝑸c = 0$, so $c _ 0 + \sum _ {j=1}^p c _ j Y _ {t-j} = 0$ $ℙ$-a.s. If $c _ 1 = \cdots = c _ p = 0$, then $c _ 0 = 0$, contradicting $c \ne 0$. Thus $\lbrace j \in \lbrace1, \dots, p\rbrace : c _ j \ne 0\rbrace$ is nonempty; let $m := \min\lbrace j \in \lbrace1, \dots, p\rbrace : c _ j \ne 0\rbrace$ be the *smallest* index with $c _ m \ne 0$! Dividing by $-c _ m \ne 0$ gives $Y _ {t-m} = -\frac{c _ 0}{c _ m} - \sum _ {j=m+1}^p \frac{c _ j}{c _ m}Y _ {t-j}$ $ℙ$-a.s. Since the right-hand side belongs to $\mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-m-1}, \dots, Y _ {t-p}\rbrace \subseteq ℳ _ {t-m-1}$, we have $Y _ {t-m} \in ℳ _ {t-m-1}$, so $𝒫 _ {t-m-1}[Y _ {t-m}] = Y _ {t-m}$ $ℙ$-a.s. and therefore $u _ {t-m} = Y _ {t-m} - 𝒫 _ {t-m-1}[Y _ {t-m}] = 0$ $ℙ$-a.s., forcing $\sigma^2 = 𝔼[u _ {t-m}^2] = 0$ (`Theorem 14.16`(3))—contradicting $\sigma^2 \gt 0$! Hence $c'𝑸c \gt 0$ for all $c \ne 0$, i.e., $𝑸 \gt 0$ is strictly positive definite and invertible, and $\alpha = 𝑸^{-1}𝔼[X _ t Y _ t]$ is unique.

**Note.** Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1362-1362; proof lines 2642-2642; manuscript p. 479.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L169-L177). Also: [`theorem_14_27_wold_innovations`](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L22-L46), [`theorem_14_27_window`](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L129-L167)
