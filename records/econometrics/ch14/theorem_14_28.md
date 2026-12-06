[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.28

**Depends on:** Definition 14.2, Definition (14.16 deterministic component and non-deterministic process), Definition (14.29 identification from autocorrelation function), Definition (14.29 AR(p) linear projection form), Theorem 14.16, Theorem 14.27

**Regime.** strictly stationary non-deterministic scalar Y_t with E[Y_t^2] < infty; arbitrary lag order p

**Delivers.** positive definiteness Q = E[X_t X_t'] > 0 and identification of best linear projection AR(p) coefficient vector (14.46)

**Statement.**
**Theorem 14.28** If $Y _ {t}$ is strictly stationary, not purely deterministic, and $𝔼\left[Y _ {t}^{2}\right]\lt\infty$, then for any $p, 𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$ and thus the coefficient vector (14.46) is identified.

**Referenced equations:**

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
The coefficient $\alpha$ is identified if $𝑸\gt0$. The proof of Theorem 14.27 (presented in Section 14.47) does not make use of the assumption that $Y _ {t}$ is an AR(p) with a MDS error. Rather, it only uses the assumption that $\sigma^{2}\gt0$. This holds in the approximate AR(p) model as well under the assumption that $Y _ {t}$ is non-deterministic. We conclude that any approximating AR(p) is identified.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.28): To apply `Theorem 14.27` directly, assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$) in addition to being strictly stationary and not purely deterministic ($\sigma _ {\mathrm{Wold}}^2 := 𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])^2] \gt 0$). Note that the text says "not purely deterministic (so that $𝔼[e _ t^2] \gt 0$)", which holds because $\mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-1}, \dots, Y _ {t-p}\rbrace \subseteq ℳ _ {t-1}$ implies $\sigma^2 := 𝔼[e _ t^2] \ge \sigma _ {\mathrm{Wold}}^2 \gt 0$! By `Theorem 14.27`, $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ is positive definite and invertible, so $\alpha = 𝑸^{-1}𝔼[X _ t Y _ t] \in ℝ^{p+1}$ is deterministic and uniquely determined, and $e _ t = Y _ t - X _ t'\alpha$ is a deterministic continuous linear transformation $\phi(Y _ t, Y _ {t-1}, \dots, Y _ {t-p}) = Y _ t - \alpha _ 0 - \sum _ {j=1}^p \alpha _ j Y _ {t-j}$ of finite lags of $Y _ t$. Therefore: (1) strict stationarity of $(Y _ t)$ implies strict stationarity of $(e _ t)$ by `Theorem 14.2`, with $\sigma^2 = 𝔼[e _ t^2] \le \mathop{\mathrm{var}}\nolimits[Y _ t] \lt \infty$ by Pythagoras's theorem; (2) if $(Y _ t)$ is also ergodic, $(e _ t)$ is ergodic by `Theorem 14.5`; (3) if $(Y _ t)$ is strong mixing with $\alpha _ Y(\ell) \to 0$, `Theorem 14.12` ($k = p$) gives $\alpha _ e(\ell) \le \alpha _ Y(\ell - p) \to 0$ for $\ell \ge p + 1$ (and if $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^\theta \lt \infty$ for some ${\theta \gt 0}$, then $\sum _ {\ell=1}^\infty \alpha _ e(\ell)^\theta \le p 4^{-\theta} + \sum _ {m=1}^\infty \alpha _ Y(m)^\theta \lt \infty$).

**Note.** Deduced immediately before the theorem box by noting that the proof of Theorem 14.27 requires only positive projection error variance sigma^2 > 0. Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1372-1372; proof lines 1370-1370; manuscript p. 479.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L48-L59). Also: [`theorem_14_28`](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L179-L188), [`theorem_14_28_window`](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L190-L198)
