[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.29 AR(p) linear projection form)

**Depends on:** Definition (14.25 AR(p) process and companion matrix)

**Statement.**
Now consider the AR(p) model (14.38). It can be written as

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

where $\alpha=\left(\alpha _ {0}, \alpha _ {1}, \ldots \alpha _ {p}\right)^{\prime}$ and $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$. The MDS assumption implies that $𝔼\left[e _ {t}\right]=0$ and $𝔼\left[X _ {t} e _ {t}\right]=0$. This means that the coefficient $\alpha$ satisfies

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

This equation is unique if $𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]$ is positive definite. It turns out that this is generically true so $\alpha$ is unique and identified.

We can extend this result to approximating AR(p) models. That is, consider the equation (14.45) without the assumption that $Y _ {t}$ is necessarily a true AR(p) with a MDS error. Instead, suppose that $Y _ {t}$ is a non-deterministic stationary process. (Recall, non-deterministic means that $\sigma^{2}\gt0$ where $\sigma^{2}$ is the projection error variance (14.19).) We then define the coefficient $\alpha$ as the best linear predictor, which is (14.46). The error $e _ {t}$ is defined by the equation (14.45). This is a linear projection model.

As in the case of any linear projection, the error $e _ {t}$ satisfies $𝔼\left[X _ {t} e _ {t}\right]=0$. This means that $𝔼\left[e _ {t}\right]=0$ and $𝔼\left[Y _ {t-j} e _ {t}\right]=0$ for $j=1, \ldots, p$. However, the error $e _ {t}$ is not necessarily a MDS nor white noise.

**Referenced equations:**

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

**Note (addendum).** Mathematical completion: Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$), so $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p})' \in L^2(\Omega; ℝ^{p+1})$ has time-invariant finite second-moment matrix $𝑸 := 𝔼[X _ t X _ t'] \in ℝ^{(p+1) \times (p+1)}$ and cross-moment vector $𝑹 := 𝔼[X _ t Y _ t] \in ℝ^{p+1}$. By finite-dimensional orthogonal projection in $L^2(\Omega, ℱ, ℙ)$, the finite-lag linear projection $𝒫[Y _ t \mid X _ t] := X _ t'\alpha$ always exists as a $ℙ$-a.s. unique random variable in $\mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-1}, \dots, Y _ {t-p}\rbrace$ satisfying the Yule-Walker normal equations $𝑸\alpha = 𝑹$ and orthogonality $𝔼[X _ t e _ t] = 0$ ($𝔼[e _ t] = 0$ and $\mathop{\mathrm{cov}}\nolimits(Y _ {t-j}, e _ t) = 0$ for $1 \le j \le p$), and the coefficient vector $\alpha = 𝑸^{-1}𝑹$ is uniquely identified if and only if $𝑸 \gt 0$ is nonsingular (`Theorem 14.27`). Note that when $Y _ t$ is NOT a true $\mathop{\mathrm{AR}}\nolimits(p)$ process, the finite-lag projection error $e _ t = Y _ t - X _ t'\alpha$ is orthogonal to $Y _ {t-1}, \dots, Y _ {t-p}$ but generally correlated with deeper lags $Y _ {t-p-1}, \dots$ AND serially correlated ($\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-1}) \ne 0$).

**Note.** Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1348-1360, 1366-1368; manuscript p. 479.
