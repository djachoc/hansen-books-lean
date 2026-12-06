[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.8

**Depends on:** Theorem 10.7, Definition (10.12 bootstrap plug-in covariance), Theorem 10.2, Theorem 10.3, Exercise 10.9

**Regime.** i.i.d. smooth-function model; inherited: Theorem 10.7.

**Delivers.** Bootstrap consistency of the plug-in covariance estimator.

**Statement.**
**Theorem 10.8** Under the assumptions of Theorem 10.7, $\widehat{𝑽} _ {\theta}^{\ast} \xrightarrow[p^{\ast}]{ } 𝑽 _ {\theta}$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 10.9."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 10.8`): Assume $Y _ 1, \dots, Y _ n$ are i.i.d. with $𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$, $\mu = 𝔼[h(Y _ 1)]$, $\Sigma = \mathop{\mathrm{var}}\nolimits[h(Y _ 1)] = 𝔼[h(Y _ 1)h(Y _ 1)'] - \mu\mu'$, and $g : U \to ℝ^k$ is $C^1$ on an open neighborhood $U \ni \mu$ so $x \mapsto 𝑮(x) = \frac{\partial}{\partial x} g(x)'$ is continuous at $\mu$. Set $W _ i = h(Y _ i) \in ℝ^m$ and $S _ i = \mathop{\mathrm{vec}}\nolimits(W _ i W _ i') \in ℝ^{m^2}$; since $𝔼[\Vert W _ i\Vert] \le (1 + 𝔼[\Vert W _ i\Vert^2])/2 \lt \infty$ and $𝔼[\Vert S _ i\Vert] = 𝔼[\Vert W _ i\Vert^2] \lt \infty$, both $\lbrace W _ i\rbrace$ and $\lbrace S _ i\rbrace$ are i.i.d. in $L^1(ℙ)$ and hence uniformly integrable. Applying `Theorem 10.2` (Bootstrap WLLN) gives $\widehat{\mu}^\ast = \frac{1}{n}\sum _ {i=1}^n W _ i^\ast \xrightarrow{p^\ast} \mu$ and $\frac{1}{n}\sum _ {i=1}^n W _ i^\ast W _ i^{\ast\prime} \xrightarrow{p^\ast} 𝔼[W _ 1 W _ 1']$. By `Theorem 10.3` (Bootstrap CMT in probability) applied first to the polynomial map $(A, v) \mapsto A - v v'$ and to $x \mapsto 𝑮(x)$ (continuous at $\mu$), we obtain $\widehat{\Sigma}^\ast = \widehat{𝑽}^\ast = \frac{1}{n}\sum _ {i=1}^n W _ i^\ast W _ i^{\ast\prime} - \widehat{\mu}^\ast\widehat{\mu}^{\ast\prime} \xrightarrow{p^\ast} 𝔼[W _ 1 W _ 1'] - \mu\mu' = \Sigma$ and $𝑮^\ast = 𝑮(\widehat{\mu}^\ast) \xrightarrow{p^\ast} 𝑮(\mu) = 𝑮$; a final application of `Theorem 10.3` to the continuous matrix multiplication $(B, C) \mapsto B' C B$ proves $\widehat{𝑽} _ \theta^\ast = 𝑮^{\ast\prime}\widehat{\Sigma}^\ast 𝑮^\ast \xrightarrow{p^\ast} 𝑮'\Sigma 𝑮 = 𝑽 _ \theta$.

**Note.** The book defers the proof to Exercise 10.9, which is marked UNVERIFIED (an exercise posed without a solution). Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 630-630; manuscript p. 274.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L2006-L2119)
