[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.6 nonparametric bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
Briefly, the bootstrap distribution is obtained by estimation on independent samples created by i.i.d. sampling (sampling with replacement) from the original dataset.

The estimate $\widehat{\theta}^{\ast}$ as described is one random draw from the distribution of estimates obtained by i.i.d. sampling from the original data. With one draw we can say relatively little. But we can repeat this exercise to obtain multiple draws from this bootstrap distribution. To distinguish between these draws we index the bootstrap samples by $b=1, \ldots, B$, and write the bootstrap estimates as $\widehat{\theta} _ {b}^{\ast}$ or $\widehat{\theta}^{\ast}(b)$.

**Note (addendum).** Mathematical completion: Formally, conditional on the sample $𝒳 _ n = (Y _ 1, \dots, Y _ n)$, each bootstrap replication $b \in \lbrace1, \dots, B\rbrace$ draws an independent index tuple $(I _ {b,1}^\ast, \dots, I _ {b,n}^\ast) \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, n\rbrace)$ and sets $Y _ {b,i}^\ast = Y _ {I _ {b,i}^\ast}$, equivalently drawing a count vector $(N _ {b,1}^\ast, \dots, N _ {b,n}^\ast) \sim \mathop{\mathrm{Multinomial}}\nolimits(n; n^{-1}, \dots, n^{-1})$ recording how many times each observation $Y _ j$ appears in replication $b$. Hence the exact conditional distribution of $\widehat{\theta}^\ast = T _ n(Y _ 1^\ast, \dots, Y _ n^\ast)$ is a finite discrete probability measure supported on at most $n^n$ atoms (or $\binom{2n-1}{n}$ atoms when $T _ n$ is permutation-symmetric), and the $B$-replication empirical measure $\widehat{G} _ {n,B}^\ast(u) = \frac{1}{B}\sum _ {b=1}^B \mathbb{1}\lbrace\widehat{\theta} _ b^\ast \le u\rbrace$ for scalar $\widehat{\theta}^\ast$ approximates the ideal conditional bootstrap CDF $G _ n^\ast(u) = ℙ^\ast(\widehat{\theta}^\ast \le u \mid 𝒳 _ n)$ uniformly at rate $O _ {p^\ast}(B^{-1/2})$: by the Dvoretzky–Kiefer–Wolfowitz–Massart inequality (Massart (1990, Theorem 1)), $ℙ^\ast\negthinspace\left(\sup _ {u \in ℝ} \vert\widehat{G} _ {n,B}^\ast(u) - G _ n^\ast(u)\vert \gt \varepsilon \thinspace\middle\vert\thinspace 𝒳 _ n\right) \le 2 e^{-2 B \varepsilon^2}$ for every ${\varepsilon \gt 0}$ and every sample realization $𝒳 _ n$.

**Note.** Section 10.6 The Bootstrap Algorithm. Source passage: Ch_10/Ch_10.md, lines 284-284, 308-308; manuscript p. 263-264.

**Note (references).** (1) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746)
