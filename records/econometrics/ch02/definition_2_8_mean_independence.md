[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.8 mean independence)

**Depends on:** Definition (2.8 CEF error), Definition (2.5 conditional expectation function)

**Statement.**
The equations

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

together imply that $m(X)$ is the CEF of $Y$ given $X$. It is important to understand that this is not a restriction. These equations hold true by definition.

The condition $𝔼[e \mid X]=0$ is implied by the definition of $e$ as the difference between $Y$ and the CEF $m(X)$. The equation $𝔼[e \mid X]=0$ is sometimes called a conditional mean restriction, because the conditional mean of the error $e$ is restricted to equal zero. The property is also sometimes called **mean independence**, for the conditional mean of $e$ is 0 and thus independent of $X$. However, it does not imply that the distribution of $e$ is independent of $X$. Sometimes the assumption " $e$ is independent of $X$ " is added as a convenient simplification, but it is not generic feature of the conditional mean. Typically and generally, $e$ and $X$ are jointly dependent even though the conditional mean of $e$ is zero.

**Note (addendum).** Mathematical completion: First, prove the converse characterization asserted in the opening sentence: if $Y = \tilde{m}(X) + \tilde{e}$ for a Borel function $\tilde{m} : ℝ^{k} \to ℝ$ with $𝔼\vert Y\vert \lt \infty$, $𝔼\vert\tilde{e}\vert \lt \infty$, and $𝔼[\tilde{e} \mid X] = 0$ $ℙ$-a.s., then $𝔼\vert\tilde{m}(X)\vert \le 𝔼\vert Y\vert + 𝔼\vert\tilde{e}\vert \lt \infty$, so linearity and `Theorem 2.3` give $𝔼[Y \mid X] = 𝔼[\tilde{m}(X) \mid X] + 𝔼[\tilde{e} \mid X] = \tilde{m}(X) + 0 = \tilde{m}(X)$ $ℙ$-a.s. Second, record the strict three-tier hierarchy for centered errors ($𝔼[e] = 0$, assuming second moments for covariance): full independence ($e {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$) $\implies$ mean independence ($𝔼[e \mid X] = 0$ $ℙ$-a.s.) $\implies$ zero covariance ($𝔼[X e] = 0$), with both reverse implications strictly false: $e = X u$ for independent $X, u \sim \mathrm{N}(0, 1)$ satisfies $𝔼[e \mid X] = 0$ but $e {\mkern5mu\mathrlap{\mkern7mu\text{/}}\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$, while $e = X^{2} - 1$ for $X \sim \mathrm{N}(0, 1)$ satisfies $𝔼[e] = 𝔼[X e] = 0$ yet $𝔼[e \mid X] = X^{2} - 1 \ne 0$.

**Note.** Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 431-442; manuscript p. 23.
