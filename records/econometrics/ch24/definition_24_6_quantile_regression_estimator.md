[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.6 quantile regression estimator)

**Depends on:** Definition (24.4 check function), Definition (24.4 best linear quantile predictor)

**Statement.**
Theorem 24.2 shows that in the linear quantile regression model the coefficient $\beta _ {\tau}$ minimizes $M(\beta ; \tau)=$ $𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} \beta\right)\right]$, the expected check function loss. The estimator of this function is the sample average

$$
    M _ {n}(\beta ; \tau)=\frac{1}{n} \sum _ {i=1}^{n} \rho _ {\tau}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) .
$$

Since $\beta _ {\tau}$ minimizes $M(\beta ; \tau)$ which is estimated by $M _ {n}(\beta ; \tau)$ the m-estimator for $\beta _ {\tau}$ is the minimizer of $M _ {n}(\beta ; \tau)$ :

$$
    \widehat{\beta} _ {\tau}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} M _ {n}(\beta ; \tau) .
$$

This is called the **Quantile Regression** estimator of $\beta _ {\tau}$.

The quantile regression residuals $\widehat{e} _ {i}(\tau)=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\tau}$ satisfy the approximate property

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} \psi _ {\tau}\left(\widehat{e} _ {i}(\tau)\right) \simeq 0 . \qquad (24.17)
$$

**Note (addendum).** Mathematical completion: Introducing slack vectors $u _ {i} = \max(Y _ {i} - X _ {i}^{\prime}\beta, 0) \ge 0$ and $v _ {i} = \max(X _ {i}^{\prime}\beta - Y _ {i}, 0) \ge 0$ casts $\min _ {\beta \in ℝ^{k}} M _ {n}(\beta; \tau)$ for $\tau \in (0, 1)$ as the bounded-below linear program $\min _ {\beta \in ℝ^{k},\thinspace u, v \in ℝ _ {+}^{n}} n^{-1}[\tau 𝟏 _ {n}^{\prime}u + (1 - \tau)𝟏 _ {n}^{\prime}v]$ subject to $𝑿\beta + u - v = 𝒀$ (dual: $\max _ {d \in [\tau - 1, \tau]^{n} : 𝑿^{\prime}d = 0} n^{-1}𝒀^{\prime}d$), so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} M _ {n}(\beta; \tau)$ is always nonempty (and compact iff $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; on compact $B \subset ℝ^{k}$, the Measurable Maximum Theorem yields a Borel-measurable selector $\widehat{\beta} _ {\tau}$). By convex subdifferential optimality (Koenker and Bassett (1978, Theorem 3.1); Koenker (2005, Theorem 2.1)), $\widehat{\beta} _ {\tau}$ minimizes $M _ {n}(\cdot; \tau)$ over $ℝ^{k}$ iff there exist $w _ {i} \in [\tau - 1, \tau]$ for $i \in 𝒵 := \lbrace i : \widehat{e} _ {i}(\tau) = 0\rbrace$ such that $\sum _ {i \notin 𝒵} X _ {i}\psi _ {\tau}(\widehat{e} _ {i}(\tau)) + \sum _ {i \in 𝒵} X _ {i}w _ {i} = 0$. Contrary to the subsequent prose remark that $\widehat{e} _ {i}(\tau) \ne 0$ for all $i$ occurs with high probability when $Y$ is continuous, whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ every basic (vertex) solution interpolates at least $k$ observations ($\vert 𝒵\vert \ge k$, with $\vert 𝒵\vert = k$ a.s. when $Y _ {i} \mid X _ {i}$ is continuous), and if $X _ {i}$ contains an intercept and $n\tau \notin ℤ$, $\widehat{e} _ {i}(\tau) \ne 0$ for all $i$ has probability *zero* since $\sum _ {i=1}^{n}(\tau - \mathbb{1}\lbrace\widehat{e} _ {i}(\tau) \lt 0\rbrace) = 0$ has no integer solution; instead, setting $\psi _ {\tau}(0) = \tau$ gives the exact bound $\bigl\Vert n^{-1}\sum _ {i=1}^{n}X _ {i}\psi _ {\tau}(\widehat{e} _ {i}(\tau))\bigr\Vert = \bigl\Vert n^{-1}\sum _ {i \in 𝒵}X _ {i}(\tau - w _ {i})\bigr\Vert \le n^{-1}\sum _ {i \in 𝒵}\Vert X _ {i}\Vert$.

**Note.** Section 24.6 Estimation. Source passage: Ch_24/Ch_24.md, lines 290-302, 305-309; manuscript p. 797.

**Note (references).** (1) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (2) Koenker, Roger and Gilbert Bassett (1978): “Regression quantiles,” *Econometrica*, 46, 33-50. · [DOI 10.2307/1913643](https://doi.org/10.2307/1913643)
