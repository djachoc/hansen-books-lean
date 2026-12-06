[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.6

**Depends on:** Definition 10.2, Exercise 10.7

**Regime.** Consistent original estimate, conditional weak limit for the centered bootstrap estimate, continuously differentiable map near the target.

**Delivers.** Conditional delta-method limit and its covariance in the normal case.

**Statement.**
**Theorem 10.6 Bootstrap Delta Method:**
If $\widehat{\mu} \underset{p}{\longrightarrow} \mu, \sqrt{n}\left(\widehat{\mu}^{\ast}-\widehat{\mu}\right) \underset{d^{\ast}}{\longrightarrow} \xi$, and $g(u)$ is continuously differentiable in a neighborhood of $\mu$, then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(g\left(\widehat{\mu}^{\ast}\right)-g(\widehat{\mu})\right) \underset{d^{\ast}}{\longrightarrow} 𝑮^{\prime} \xi
$$

where $𝑮(x)=\frac{\partial}{\partial x} g(x)^{\prime}$ and $𝑮=𝑮(\mu)$. In particular, if $\xi \sim \mathrm{N}(0, 𝑽)$ then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(g\left(\widehat{\mu}^{\ast}\right)-g(\widehat{\mu})\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑮^{\prime} 𝑽 𝑮\right) .
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 10.7."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.6`): Assume $a _ n \to \infty$ ($a _ n \gt 0$), $\widehat{\theta} _ n \xrightarrow{p} \theta \in ℝ^m$, $a _ n(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n) \xrightarrow{d^\ast} \xi \sim \mathrm{N}(0, \Sigma)$ (${\Sigma \ge 0}$), and $g : U \to ℝ^k$ is continuously differentiable ($C^1$) on an open neighborhood $U \subset ℝ^m$ of $\theta$ with Jacobian $𝑮(u) = \frac{\partial}{\partial u} g(u)' \in ℝ^{m \times k}$ and $𝑮 = 𝑮(\theta)$ (defining $g(\widehat{\theta} _ n^\ast)$ measurably outside $U$). Choose ${\delta \gt 0}$ so the closed ball $\overline{B}(\theta, 2\delta) \subset U$. Because $a _ n \to \infty$ and $Z _ n^\ast = a _ n(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n) \xrightarrow{d^\ast} \xi$, Bootstrap Slutsky (`Definition 10.2`) gives $\widehat{\theta} _ n^\ast - \widehat{\theta} _ n = a _ n^{-1} Z _ n^\ast \xrightarrow{p^\ast} 0$, while $\widehat{\theta} _ n \xrightarrow{p} \theta$ gives $\widehat{\theta} _ n \xrightarrow{p^\ast} \theta$ by `Theorem 10.1`; hence $\widehat{\theta} _ n^\ast \xrightarrow{p^\ast} \theta$ and the indicator $I _ n^\ast = \mathbb{1}\lbrace\widehat{\theta} _ n \in B(\theta, \delta),\thinspace \widehat{\theta} _ n^\ast \in B(\theta, 2\delta)\rbrace \xrightarrow{p^\ast} 1$. On $\lbrace I _ n^\ast = 1\rbrace$, the line segment between $\widehat{\theta} _ n$ and $\widehat{\theta} _ n^\ast$ lies inside $\overline{B}(\theta, 2\delta) \subset U$, so the Fundamental Theorem of Calculus along $t \mapsto g(\widehat{\theta} _ n + t(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n))$ yields $a _ n(g(\widehat{\theta} _ n^\ast) - g(\widehat{\theta} _ n)) = \widetilde{𝑮} _ n^{\ast\prime} Z _ n^\ast$ where $\widetilde{𝑮} _ n^\ast = \int _ 0^1 𝑮(\widehat{\theta} _ n + t(\widehat{\theta} _ n^\ast - \widehat{\theta} _ n))\thinspace dt$ on $\lbrace I _ n^\ast = 1\rbrace$ (and $\widetilde{𝑮} _ n^\ast = 𝑮$ on $\lbrace I _ n^\ast = 0\rbrace$). For any ${\epsilon \gt 0}$, continuity of $𝑮(\cdot)$ at $\theta$ gives $\eta \in (0, 2\delta)$ such that $\Vert u - \theta\Vert \le \eta \implies \Vert 𝑮(u) - 𝑮\Vert \le \epsilon$, whence $\lbrace\Vert\widetilde{𝑮} _ n^\ast - 𝑮\Vert \gt \epsilon\rbrace \subset \lbrace I _ n^\ast = 0\rbrace \cup \lbrace\Vert\widehat{\theta} _ n - \theta\Vert \gt \eta\rbrace \cup \lbrace\Vert\widehat{\theta} _ n^\ast - \theta\Vert \gt \eta\rbrace$, proving $\widetilde{𝑮} _ n^\ast \xrightarrow{p^\ast} 𝑮$; also $a _ n(g(\widehat{\theta} _ n^\ast) - g(\widehat{\theta} _ n)) - \widetilde{𝑮} _ n^{\ast\prime} Z _ n^\ast$ vanishes on $\lbrace I _ n^\ast = 1\rbrace$ and hence is $o _ {p^\ast}(1)$. By Bootstrap Slutsky (`Definition 10.2`) and `Theorem 10.5`, $a _ n(g(\widehat{\theta} _ n^\ast) - g(\widehat{\theta} _ n)) = 𝑮' Z _ n^\ast + (\widetilde{𝑮} _ n^\ast - 𝑮)' Z _ n^\ast + o _ {p^\ast}(1) \xrightarrow{d^\ast} 𝑮'\xi \sim \mathrm{N}(0, 𝑮'\Sigma 𝑮)$ (van der Vaart (1998, Theorem 23.5)). Note that if $𝑮 = 0$ and $\nabla^2 g(\theta) = 𝑯 \neq 0$, the first-order limit degenerates to ${0}$, while at the second-order rate $a _ n^2 = n$ the bootstrap *fails*: $n(g(\bar{Y}^\ast) - g(\bar{Y})) = \sqrt{n}\nabla g(\bar{Y})'[\sqrt{n}(\bar{Y}^\ast - \bar{Y})] + \frac{1}{2}[\sqrt{n}(\bar{Y}^\ast - \bar{Y})]'𝑯[\sqrt{n}(\bar{Y}^\ast - \bar{Y})] + o _ {p^\ast}(1) \Rightarrow (𝑯Z)'Z^\ast + \frac{1}{2}Z^{\ast\prime}𝑯Z^\ast \neq \frac{1}{2}Z^{\ast\prime}𝑯Z^\ast$ (Babu (1984)).

**Note.** The book defers the proof to Exercise 10.7, which is marked UNVERIFIED (an exercise posed without a solution). Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 583-594; manuscript p. 273.

**Note (references).** (1) Babu, Gutti Jogesh (1984): “Bootstrapping statistics with linear combinations of chi-squares as weak limit,” *Sankhyā, Series A*, 46, 85-93. · No DOI, ISBN or JSTOR identifier found. (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L266-L378)
