[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.3 LAD estimator)

**Depends on:** Definition (24.2 linear median regression model), Definition (24.2 best linear median predictor)

**Statement.**
Theorem 24.1 shows that in the linear median regression model the median regression coefficient minimizes $M(\beta)=𝔼\left\vert Y-X^{\prime} \beta\right\vert$, the expected absolute error. The sample estimator of this function is the average of absolute errors

$$
    M _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left\vert Y _ {i}-X _ {i}^{\prime} \beta\right\vert .
$$

This is similar to the classical average of squared errors function but instead is the average of absolute errors. By not squaring the errors, $M _ {n}(\beta)$ puts less penalty on large errors relative to the average of squared errors function.

Since $\beta$ minimizes $M(\beta)$ which is estimated by $M _ {n}(\beta)$ the m-estimator for $\beta$ is the minimizer of $M _ {n}(\beta)$ :

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} M _ {n}(\beta) .
$$

This is called the **Least Absolute Deviations (LAD)** estimator of $\beta$ as it minimizes the sum of absolute "deviations" of $Y _ {i}$ from the fitted value $X _ {i}^{\prime} \beta$. The function $\widehat{m}(x)=x^{\prime} \widehat{\beta}$ is the **median regression** estimator.

**Note (addendum).** Mathematical completion: Splitting $Y _ {i} - X _ {i}^{\prime}\beta = u _ {i} - v _ {i}$ with $u _ {i}, v _ {i} \ge 0$ rewrites LAD minimization over $ℝ^{k}$ as the bounded-below linear program $\min _ {\beta \in ℝ^{k},\thinspace u, v \in ℝ _ {+}^{n}} n^{-1}\sum _ {i=1}^{n}(u _ {i} + v _ {i})$ subject to $𝑿\beta + u - v = 𝒀$ (dual: $\max _ {d \in [-1, 1]^{n} : 𝑿^{\prime}d = 0} n^{-1}𝒀^{\prime}d$), so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} M _ {n}(\beta)$ is always nonempty (and compact iff $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$). By convex subdifferential calculus (Koenker and Bassett (1978, Theorem 3.1); Koenker (2005, Theorem 2.1)), $\widehat{\beta}$ minimizes $M _ {n}$ if and only if there exist multipliers $w _ {i} \in [-1, 1]$ on the zero-residual set $𝒵 := \lbrace i : \widehat{e} _ {i} = 0\rbrace$ such that $\sum _ {i \notin 𝒵} X _ {i}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i}) + \sum _ {i \in 𝒵} X _ {i}w _ {i} = 0$. Refining the subsequent remark that $\widehat{e} _ {i} \ne 0$ for all $i$ can occur under continuous $Y$ (true for non-vertex minimizers, which exist only when the argmin is not a singleton: with an intercept only and $n$ even, every interior point of $[Y _ {(n/2)}, Y _ {(n/2+1)}]$ minimizes and has all $\widehat{e} _ {i} \ne 0$), whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ every basic (vertex) LAD solution has $\vert 𝒵\vert \ge k$ exact zero residuals (and when $Y _ {i} \mid X _ {i}$ is continuous with an intercept in $X _ {i}$ and $n$ odd, $\widehat{e} _ {i} \ne 0$ for all $i$ has probability zero because $\sum _ {i=1}^{n}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i})$ is a sum of $n$ odd ${\pm 1}$ terms and cannot vanish); instead, $\bigl\Vert n^{-1}\sum _ {i=1}^{n}X _ {i}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i})\bigr\Vert = \bigl\Vert n^{-1}\sum _ {i \in 𝒵}X _ {i}w _ {i}\bigr\Vert \le n^{-1}\sum _ {i \in 𝒵}\Vert X _ {i}\Vert$.

**Note.** Subsequent prose defines the LAD residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime}\widehat{\beta}$ and notes the approximate sample first-order condition $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}\mathop{\mathrm{sgn}}\nolimits(\widehat{e} _ {i})\simeq 0$. Section 24.3 Least Absolute Deviations. Source passage: Ch_24/Ch_24.md, lines 110-124; manuscript p. 791-792.

**Note (references).** (1) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (2) Koenker, Roger and Gilbert Bassett (1978): “Regression quantiles,” *Econometrica*, 46, 33-50. · [DOI 10.2307/1913643](https://doi.org/10.2307/1913643)
