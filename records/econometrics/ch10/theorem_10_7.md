[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.7

**Depends on:** Definition 10.2, Theorem 10.4, Theorem 10.6, Exercise 10.8, Theorem 6.10

**Regime.** i.i.d. observations, square-integrable transformed observations, continuous derivative near their mean; inherited: Theorem 6.10.

**Delivers.** Conditional asymptotic normality of a smooth function of sample averages.

**Statement.**
**Theorem 10.7** Under the assumptions of Theorem 6.10, that is, if $Y _ {i}$ is i.i.d., $\mu=𝔼[h(Y)], \theta=g(\mu), 𝔼\Vert h(Y)\Vert^{2}\lt\infty$, and $𝑮(x)=\frac{\partial}{\partial x} g(x)^{\prime}$ is continuous in a neighborhood of $\mu$, for $\widehat{\theta}=g(\widehat{\mu})$ with $\widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}\right)$ and $\widehat{\theta}^{\ast}=g\left(\widehat{\mu}^{\ast}\right)$ with $\widehat{\mu}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}^{\ast}\right)$, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

where $𝑽 _ {\theta}=𝑮^{\prime} 𝑽 𝑮, 𝑽=𝔼\left[(h(Y)-\mu)(h(Y)-\mu)^{\prime}\right]$ and $𝑮=𝑮(\mu)$.

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 10.8."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.7`): Assume $Y _ 1, \dots, Y _ n$ are i.i.d., $h : 𝒴 \to ℝ^m$ is Borel measurable with $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$ (equivalent to existence and finiteness of $\Sigma = \mathop{\mathrm{var}}\nolimits[h(Y _ 1)] \in ℝ^{m \times m}$), $\mu = 𝔼[h(Y _ 1)]$, and $g : U \to ℝ^k$ is continuously differentiable ($C^1$) on an open neighborhood $U \subset ℝ^m$ of $\mu$ with $𝑮 = \frac{\partial}{\partial x} g(\mu)' \in ℝ^{m \times k}$. Set $W _ i = h(Y _ i)$ ($i = 1, \dots, n$); then $W _ 1, \dots, W _ n$ are i.i.d. in $L^2(ℙ)$ with $𝔼[W _ i] = \mu$ and $\mathop{\mathrm{var}}\nolimits(W _ i) = \Sigma$, and under nonparametric resampling $W _ i^\ast = h(Y _ i^\ast) = W _ {I _ i^\ast}$ is an exact bootstrap resample from $(W _ 1, \dots, W _ n)$ with $\widehat{\mu} = \bar{W}$ and $\widehat{\mu}^\ast = \bar{W}^\ast$. By `Theorem 6.1`, $\widehat{\mu} \xrightarrow{p} \mu$; by `Theorem 10.4` applied to $(W _ 1, \dots, W _ n)$, $\sqrt{n}(\widehat{\mu}^\ast - \widehat{\mu}) \xrightarrow{d^\ast} \mathrm{N}(0, \Sigma)$. Applying `Theorem 10.6` with $a _ n = \sqrt{n}$, $\widehat{\theta} _ n = \widehat{\mu}$, $\widehat{\theta} _ n^\ast = \widehat{\mu}^\ast$, and smooth map $g$ immediately yields $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) = \sqrt{n}(g(\widehat{\mu}^\ast) - g(\widehat{\mu})) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑽 _ \theta)$ where $𝑽 _ \theta = 𝑮'\Sigma 𝑮$ (allowing $𝑽 _ \theta \ge 0$ possibly singular under $\mathrm{N}(0, 0) = \delta _ 0$).

**Note.** The book defers the proof to Exercise 10.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 600-606; manuscript p. 273.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L746-L777)
