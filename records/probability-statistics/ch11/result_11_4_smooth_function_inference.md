[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Result (11.4 smooth function inference)

**Depends on:** Definition (11.4 smooth function model), Result (11.2 inference for a transformed mean), Theorem 8.9

**Regime.** i.i.d. observations, finite second moment of the transformed vector and continuous derivative of h at θ, inherited: Theorem 8.9.

**Delivers.** Delta-method normal limit and plug-in covariance estimate for a smooth function of moments.

**Statement.**
The asymptotic distribution of $\widehat{\beta}$ is provided by Theorem 8.9

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}=𝑯^{\prime} 𝑽 _ {\boldsymbol{\theta}} 𝑯, 𝑽 _ {\theta}=\mathop{\mathrm{var}}\nolimits[g(X)]$ and $𝑯=\frac{\partial}{\partial \theta} h(\theta)^{\prime}$.

The asymptotic covariance matrix $𝑽 _ {\beta}$ is estimated by replacing the components by sample estimators. The estimator of $𝑽 _ {\theta}$ is (11.1), that of $𝑯$ is

$$
    \widehat{𝑯}=\frac{\partial}{\partial \theta} h(\widehat{\theta})^{\prime},
$$

and that of $𝑽 _ {\beta}$ is

$$
    \widehat{𝑽} _ {\beta}=\widehat{𝑯}^{\prime} \widehat{𝑽} _ {\theta} \widehat{𝑯} .
$$

This estimator is consistent: $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\theta}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(g\left(X _ {i}\right)-\widehat{\theta}\right)\left(g\left(X _ {i}\right)-\widehat{\theta}\right)^{\prime} . \qquad (11.1)
$$

**Proof.** Not proved in source. The book says: “The asymptotic distribution of β̂ is provided by Theorem 8.9”.

**Note (addendum).** Mathematical completion (omitted proof of smooth-function asymptotics and plug-in covariance consistency): Assume $X _ {1}, \dots, X _ {n} \in ℝ^{m}$ are i.i.d., $g : ℝ^{m} \to ℝ^{\ell}$ is Borel measurable with $𝔼\Vert g(X)\Vert^{2} \lt \infty$, $n \ge 2$, and $h : U \to ℝ^{k}$ (extended Borel-measurably outside open $U \subseteq ℝ^{\ell}$ containing $\theta = 𝔼[g(X)]$) is continuously differentiable on $U$, where under the book's transposed-Jacobian convention $𝑯(u) = \frac{\partial}{\partial u}h(u)^{\prime} \in ℝ^{\ell \times k}$ has $(a, b)$ entry $\partial h _ {b}(u)/\partial u _ {a}$ (a nondegenerate Gaussian limit $𝑽 _ {\beta} \gt 0$ additionally requires $\mathop{\mathrm{rank}}\nolimits(𝑽 _ {\theta}^{1/2}𝑯) = k$; if $𝑯^{\prime}𝑽 _ {\theta}𝑯 = 𝟎$, the $\sqrt{n}$-limit degenerates to $\delta _ {0}$). *Proof* (cf. Theorem 8.9, Theorem 8.10, `hansen_2022_econometrics :: Theorem 6.8`, `hansen_2022_econometrics :: Theorem 6.10`, and van der Vaart (1998, Theorem 3.1)): By `Result (11.2 inference for a transformed mean)`, $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \xi \sim \mathrm{N}(0, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$, whence $\widehat{\theta} - \theta = n^{-1/2}\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{p} 0$ by Theorem 8.7 (and $\widehat{\beta} = h(\widehat{\theta}) \xrightarrow{p} \beta$ by Theorem 7.7; `hansen_2022_econometrics :: Theorem 6.9`). Fix a convex open ball $B(\theta, r _ {0}) \subseteq U$, so $ℙ[E _ {n}] \to 1$ for $E _ {n} := \lbrace\widehat{\theta} \in B(\theta, r _ {0})\rbrace$. On $E _ {n}$, applying the scalar Mean Value Theorem to each coordinate $h _ {b}$ ($1 \le b \le k$) along the segment between $\theta$ and $\widehat{\theta}$ gives $h _ {b}(\widehat{\theta}) - h _ {b}(\theta) = \nabla h _ {b}(\theta _ {n,b}^{\ast})^{\prime}(\widehat{\theta} - \theta)$ for intermediate points $\theta _ {n,b}^{\ast}$ satisfying $\Vert\theta _ {n,b}^{\ast} - \theta\Vert \le \Vert\widehat{\theta} - \theta\Vert \xrightarrow{p} 0$. Stacking the $k$ coordinates yields $\sqrt{n}(\widehat{\beta} - \beta) = \widetilde{𝑯} _ {n}^{\prime}\sqrt{n}(\widehat{\theta} - \theta)$ on $E _ {n}$, where column $b$ of $\widetilde{𝑯} _ {n}$ is $\nabla h _ {b}(\theta _ {n,b}^{\ast})$. By continuity of $u \mapsto 𝑯(u)$ at $\theta$ and Theorem 7.7, $\widetilde{𝑯} _ {n} \xrightarrow{p} 𝑯$ and $\widehat{𝑯} = 𝑯(\widehat{\theta}) \xrightarrow{p} 𝑯$ (note that total Fréchet differentiability of $h$ at $\theta$ alone already suffices for $\sqrt{n}(\widehat{\beta} - \beta) = 𝑯^{\prime}\sqrt{n}(\widehat{\theta} - \theta) + o _ {p}(1)$ by van der Vaart (1998, Theorem 3.1)). By Theorem 8.7 and Theorem 5.15, $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} 𝑯^{\prime}\xi \sim \mathrm{N}(0, 𝑯^{\prime}𝑽 _ {\theta}𝑯)$, and continuity of matrix multiplication gives $\widehat{𝑽} _ {\beta} = \widehat{𝑯}^{\prime}\widehat{𝑽} _ {\theta}\widehat{𝑯} \xrightarrow{p} 𝑯^{\prime}𝑽 _ {\theta}𝑯 = 𝑽 _ {\beta}$ (with $\widehat{𝑽} _ {\beta} \ge 0$ on $\lbrace\widehat{\theta} \in U\rbrace$).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 137-157; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L512-L542)
