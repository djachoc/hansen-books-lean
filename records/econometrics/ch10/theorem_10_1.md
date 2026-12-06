[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.1

**Depends on:** Definition 10.1

**Regime.** Ordinary convergence in probability of the original sequence.

**Delivers.** Convergence in bootstrap probability to the same limit.

**Statement.**
**Theorem 10.1** If $Z _ {n} \xrightarrow[p]{ } Z$ as $n \rightarrow \infty$ then $Z _ {n} \xrightarrow[p^{\ast}]{ } Z$.

**Proof.**
Fix ${\epsilon\gt0}$. Since $Z _ {n} \xrightarrow[p]{ } Z$ there is an $n$ sufficiently large such that

$$
    ℙ\left[\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon\right]\lt\epsilon .
$$

Since the event $\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon$ is non-random under the conditional probability $ℙ^{\ast}$, for such $n$,

$$
    ℙ^{\ast}\left[\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon\right]=\left\lbrace\begin{array}{cc}
    0 & \text { with probability exceeding } 1-\epsilon \cr
    1 & \text { with probability less than } \epsilon .
    \end{array}\right.
$$

Since $\varepsilon$ is arbitrary we conclude $ℙ^{\ast}\left[\left\Vert Z _ {n}-Z\right\Vert\gt\epsilon\right] \xrightarrow[p]{ } 0$ as required.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.1`): The printed proof's intermediate identity $ℙ^\ast[\Vert Z _ n - Z\Vert \gt \epsilon] = \mathbb{1}\lbrace\Vert Z _ n - Z\Vert \gt \epsilon\rbrace \in \lbrace0, 1\rbrace$ implicitly assumes that **both $Z _ n$ and $Z$ are $\sigma(𝒳 _ n)$-measurable** (for instance when $Z _ n = T _ n(Y _ 1, \dots, Y _ n)$ is a sample statistic and $Z = c \in ℝ^m$ is a deterministic constant; counterexample to the ${\lbrace0, 1\rbrace}$ step: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $Z _ n = \sum _ {i=1}^n 2^{-i} Y _ i$, and $Z = \sum _ {i=1}^\infty 2^{-i} Y _ i$, then $Z _ n \xrightarrow{p} Z$ while $Z - Z _ n = \sum _ {i=n+1}^\infty 2^{-i} Y _ i$ is independent of $𝒳 _ n$, so $ℙ^\ast(\Vert Z _ n - Z\Vert \gt \epsilon) = ℙ(\vert Z - Z _ n\vert \gt \epsilon) \in (0, 1){}$). Nevertheless, `Theorem 10.1` holds in complete generality for *arbitrary* $ℱ$-measurable random vectors $Z _ n, Z$ on $(\Omega, ℱ, ℙ)$: for every ${\epsilon, \delta \gt 0}$, Markov's inequality and the law of iterated expectations yield $ℙ(ℙ^\ast(\Vert Z _ n - Z\Vert \gt \epsilon) \gt \delta) \le \delta^{-1}𝔼[ℙ^\ast(\Vert Z _ n - Z\Vert \gt \epsilon)] = \delta^{-1}ℙ(\Vert Z _ n - Z\Vert \gt \epsilon) \to 0$ as $n \to \infty$.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 552-552; proof lines 1644-1659; manuscript p. 271.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L668-L689). Also: [`theorem_10_1_condExp`](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L691-L723)
