[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.10

**Depends on:** Definition (28.16 post-model-selection estimator), Theorem 28.17

**Regime.** Exact finite-sample normal model $\widehat{\theta}\sim\mathrm{N}(\theta,𝑰 _ K)$ with threshold $c$ and non-centrality parameter $\lambda=\theta'\theta$.

**Delivers.** Exact closed-form MSE $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}]=K+(2\lambda-K)F _ {K+2}(c,\lambda)-\lambda F _ {K+4}(c,\lambda)$ in terms of non-central chi-square CDFs.

**Statement.**
**Theorem 28.10** If $\widehat{\theta} \sim \mathrm{N}\left(\theta, 𝑰 _ {K}\right)$ then

$$
    \mathop{\mathrm{mse}}\nolimits\left[\hat{\theta} _ {\mathrm{pms}}\right]=K+(2 \lambda-K) F _ {K+2}(c, \lambda)-\lambda F _ {K+4}(c, \lambda)
$$

where $F _ {r}(x, \lambda)$ is the non-central chi-square distribution function with $r$ degrees of freedom and non-centrality parameter $\lambda=\theta^{\prime} \theta$.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[X h\left(X^{\prime} X\right)\right] & =\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]  \qquad (28.38)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[X^{\prime} X h\left(X^{\prime} X\right)\right] & =K 𝔼\left[h\left(Q _ {K+2}\right)\right]+\lambda 𝔼\left[h\left(Q _ {K+4}\right)\right] \qquad (28.39)
    \end{aligned}
$$

**Proof.**
By the quadratic structure we can calculate that

$$
    \begin{aligned}
    \mathop{\mathrm{MSE}}\nolimits\left[\widehat{\theta}^{\ast}\right] & =𝔼\left[\left(\widehat{\theta}-\theta-\widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right)^{\prime}\left(\widehat{\theta}-\theta-\widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right)\right] \cr
    & =𝔼\left[(\widehat{\theta}-\theta)^{\prime}(\widehat{\theta}-\theta)\right]-𝔼\left[\widehat{\theta}^{\prime} \widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right]+2 𝔼\left[\theta^{\prime} \widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{\prime} \widehat{\theta} \leq c\right\rbrace\right] \cr
    & =K-K 𝔼\left[\mathbb{1}\left\lbrace Q _ {K+2} \leq c\right\rbrace\right]-\lambda 𝔼\left[\mathbb{1}\left\lbrace Q _ {K+4} \leq c\right\rbrace\right]+2 \lambda 𝔼\left[\mathbb{1}\left\lbrace Q _ {K+2} \leq c\right\rbrace\right] \cr
    & =K+(2 \lambda-K) F _ {K+2}(c, \lambda)-\lambda F _ {K+4}(c, \lambda) .
    \end{aligned}
$$

The third equality uses the two results from Theorem 28.17, setting $h(u)=\mathbb{1}\lbrace u \leq c\rbrace$.

**Note (addendum).** Mathematical completion (exact algebra, limiting regimes, and Leeb and Pötscher (2005) worst-case risk divergence): (1) *Proof details*: Assume $K \ge 1$ and $c \ge 0$ (for $c \lt 0$, $F _ {r}(c, \lambda) = 0$ and $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] = K$ trivially). Using $(\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace)^{2} = \mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace$, expanding $\Vert\widehat{\theta} - \theta - \widehat{\theta}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace\Vert^{2}$ yields $\Vert\widehat{\theta} - \theta\Vert^{2} + (\Vert\widehat{\theta}\Vert^{2} - 2\widehat{\theta}^{\prime}(\widehat{\theta} - \theta))\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace = \Vert\widehat{\theta} - \theta\Vert^{2} - \Vert\widehat{\theta}\Vert^{2}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace + 2\theta^{\prime}\widehat{\theta}\mathbb{1}\lbrace\Vert\widehat{\theta}\Vert^{2} \le c\rbrace$, and applying `Theorem 28.17` with bounded Borel $h(u) = \mathbb{1}\lbrace u \le c\rbrace$ yields $K + (2\lambda - K)F _ {K+2}(c, \lambda) - \lambda F _ {K+4}(c, \lambda)$ (Judge and Bock (1978, Theorem 3.2.1)). (2) *Limiting cases*: For fixed $c \ge 0$ as $\lambda = \Vert\theta\Vert^{2} \to \infty$, representing $Q _ {r} = \Vert Z + \mu _ {r}\Vert^{2}$ ($Z \sim \mathrm{N}(0, 𝑰 _ {r})$, $\Vert\mu _ {r}\Vert^{2} = \lambda$) gives $F _ {r}(c, \lambda) \le ℙ[\Vert Z\Vert \ge \sqrt{\lambda} - \sqrt{c}] \le 2e^{-(\sqrt{\lambda} - \sqrt{c})^{2}/(4r)}$ for $\lambda \gt c$, so $\lambda F _ {K+2}(c, \lambda) \to 0$, $\lambda F _ {K+4}(c, \lambda) \to 0$, and $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] \to K$ (for $K = 1, c = 2$ [AIC], the exact maximum MSE is ${\approx 1.6505}$ at ${\lambda \approx 3.55}$, slightly above the text's rough ${1.5}$). (3) *Pointwise vs uniform asymptotics for BIC*: In the text's remark "As $c \to \infty$, $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] \to \lambda$. The latter fact implies that the PMS estimator based on the BIC has $\mathrm{MSE} \to \infty$ as $n \to \infty$", note that at a *fixed* $\lambda$ in $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑰 _ {K})$, $c _ {n} = K\log n \to \infty$ sends $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta} _ {\mathrm{pms}}] \to \lambda \lt \infty$, whereas in an $n$-observation model $\widehat{\theta} _ {n} = \sqrt{n}\widehat{\beta} _ {n} \sim \mathrm{N}(\sqrt{n}\beta, 𝑰 _ {K})$ ($\lambda _ {n} = n\Vert\beta\Vert^{2}$), for every *fixed* $\beta \in ℝ^{K}$, $n\thinspace\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{pms,BIC}}] \to K\mathbb{1}\lbrace\beta \ne 0\rbrace$, *yet* worst-case scaled risk over $\beta \in ℝ^{K}$ diverges to $+\infty$ (Leeb and Pötscher (2005, Section 2.1); Yang (2005, Theorem 1)): evaluating at Pitman/moderate local parameters $\beta _ {n}$ with $\lambda _ {n} = n\Vert\beta _ {n}\Vert^{2} = c _ {n}/2 = \frac{K}{2}\log n$, Chebyshev's inequality on $Q _ {r} \sim \chi _ {r}^{2}(c _ {n}/2)$ ($𝔼[Q _ {r}] = r + c _ {n}/2$, $\mathop{\mathrm{var}}\nolimits[Q _ {r}] = 2r + 2c _ {n}$) gives $F _ {K+2}(c _ {n}, c _ {n}/2) \to 1$ and $F _ {K+4}(c _ {n}, c _ {n}/2) \to 1$, whence $\sup _ {\beta \in ℝ^{K}} n\thinspace\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{pms,BIC}}] \ge K + (c _ {n} - K)(1 + o(1)) - \frac{c _ {n}}{2}(1 + o(1)) = \frac{K}{2}\log n\thinspace(1 + o(1)) \to \infty$.

**Note.** In the proof in Section 28.32, $\widehat{\theta}^\ast$ denotes $\widehat{\theta} _ {\mathrm{pms}}$. Section 28.16 The MSE of Model Selection Estimators. Source passage: Ch_28/Ch_28.md, lines 873-879; proof lines 1917-1928; manuscript p. 891.

**Note (references).** (1) Judge, George G. and M. E. Bock (1978): *The Statistical Implications of Pre-Test and Stein-Rule Estimators in Econometrics*, North-Holland. · [ISBN 0-7204-0729-X](https://openlibrary.org/isbn/072040729X) (2) Leeb, Hannes and Benedikt M. Pötscher (2005): “Model selection and inference: Facts and fiction,” *Econometric Theory*, 21, 21-59. · [DOI 10.1017/s0266466605050036](https://doi.org/10.1017/s0266466605050036) (3) Yang, Yuhong (2005): “Can the strengths of AIC and BIC be shared? A conflict between model identification and regression estimation,” *Biometrika*, 92, 937-950. · [DOI 10.1093/biomet/92.4.937](https://doi.org/10.1093/biomet/92.4.937)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/NoncentralMoments.lean#L437-L505)
