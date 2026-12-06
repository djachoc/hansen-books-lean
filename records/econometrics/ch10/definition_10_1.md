[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition 10.1

**Depends on:** Definition (10.10 bootstrap probability and expectation)

**Statement.**
**Definition 10.1** We say that a random vector $Z _ {n}^{\ast}$ **converges in bootstrap probability** to $Z$ as $n \rightarrow \infty$, denoted $Z _ {n}^{\ast} \xrightarrow[p^{\ast}]{ } Z$, if for all ${\epsilon\gt0}$

$$
    ℙ^{\ast}\left[\left\Vert Z _ {n}^{\ast}-Z\right\Vert\gt\epsilon\right] \underset{p}{\longrightarrow} 0 .
$$

**Note (addendum).** Mathematical completion: On the joint product probability space $(\Omega \times \Omega^\ast, ℱ \otimes ℱ^\ast, ℙ \otimes ℙ^\ast)$ where $ℙ^\ast(A)(\omega) = ℙ _ {ℙ \otimes ℙ^\ast}(A \mid \sigma(𝒳 _ n))(\omega)$, conditional convergence in probability $Z _ n^\ast \xrightarrow{p^\ast} Z$ is **equivalent** to unconditional convergence in probability $\Vert Z _ n^\ast - Z\Vert \overset{ℙ \otimes ℙ^\ast\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ (Giné and Zinn (1990, Section 2); van der Vaart (1998, Section 23.1)): for any ${\epsilon \gt 0}$, $U _ n(\epsilon) = ℙ^\ast(\Vert Z _ n^\ast - Z\Vert \gt \epsilon)$ takes values in $[0, 1]$, so if $U _ n(\epsilon) \xrightarrow{p} 0$ then bounded convergence gives $(ℙ \otimes ℙ^\ast)(\Vert Z _ n^\ast - Z\Vert \gt \epsilon) = 𝔼[U _ n(\epsilon)] \to 0$, and conversely if $𝔼[U _ n(\epsilon)] \to 0$ then Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) gives $ℙ(U _ n(\epsilon) \gt \delta) \le \delta^{-1}𝔼[U _ n(\epsilon)] \to 0$ for every ${\delta \gt 0}$; equivalently, $Z _ n^\ast \xrightarrow{p^\ast} Z$ iff the conditional Ky Fan metric $𝔼^\ast[\min(1, \Vert Z _ n^\ast - Z\Vert)] \xrightarrow{p} 0$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 538-542; manuscript p. 271.

**Note (references).** (1) Giné, Evarist and Joel Zinn (1990): “Bootstrapping general empirical measures,” *The Annals of Probability*, 18, 851-869. · [DOI 10.1214/aop/1176990862](https://doi.org/10.1214/aop/1176990862) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
