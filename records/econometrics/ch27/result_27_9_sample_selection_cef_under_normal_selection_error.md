[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.9 sample selection CEF under normal selection error)

**Depends on:** Definition (27.3 inverse Mills ratio), Exercise 27.7

**Regime.** latent linear regression Y = X'beta + e with E[e &#124; X] = 0, binary selection S = 1{X'gamma + u > 0}, linear projection e = rho u + varepsilon with (e, u) independent of X, u and varepsilon mutually independent, and u ~ N(0, 1)

**Delivers.** selected-sample conditional expectation E[Y &#124; X, S = 1] = X'beta + rho lambda(X'gamma)

**Statement.**
To understand the effect of sample selection it is useful to view sampling as a two-stage process. In the first stage the random variables $(Y, X)$ are drawn. In the second stage the pair is either selected into the sample $(S=1)$ or unobserved $(S=0)$. The sample then consists of the pairs $(Y, X)$ for which $S=1$. Suppose that the variables satisfy the latent regression model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$.

To understand this further suppose that selection can be modelled as $S=\mathbb{1}\left\lbrace X^{\prime} \gamma+u\gt0\right\rbrace$ for some error $u$.

Given this framework we can write the CEF of $Y$ in the selected sample as

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+𝔼\left[e \mid u\gt-X^{\prime} \gamma\right] .
$$

Let $e=\rho u+\varepsilon$ be the projection of $e$ on $u$. Suppose that the errors are independent of $X$, and $u$ and $\varepsilon$ are mutually independent. Then the above expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho 𝔼\left[u \mid u\gt-X^{\prime} \gamma\right]=X^{\prime} \beta+\rho g\left(X^{\prime} \gamma\right)
$$

for some function $g(u)$. When $u \sim \mathrm{\nobreakspace N}(0,1), g(u)=\phi(u) / \Phi(u)=\lambda(u)$ (see Exercise 27.7) so the expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho \lambda\left(X^{\prime} \gamma\right) . \qquad (27.6)
$$

**Proof.**
Then the CEF in the observed (selected) sample is

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+𝔼[e \mid X, S=1] .
$$

Given this framework we can write the CEF of $Y$ in the selected sample as

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+𝔼\left[e \mid u\gt-X^{\prime} \gamma\right] .
$$

Let $e=\rho u+\varepsilon$ be the projection of $e$ on $u$. Suppose that the errors are independent of $X$, and $u$ and $\varepsilon$ are mutually independent. Then the above expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho 𝔼\left[u \mid u\gt-X^{\prime} \gamma\right]=X^{\prime} \beta+\rho g\left(X^{\prime} \gamma\right)
$$

for some function $g(u)$. When $u \sim \mathrm{\nobreakspace N}(0,1), g(u)=\phi(u) / \Phi(u)=\lambda(u)$ (see Exercise 27.7) so the expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho \lambda\left(X^{\prime} \gamma\right) . \qquad (27.6)
$$

**Note (addendum).** Mathematical completion (exact hypotheses and omitted derivation of $g(u) = \lambda(u){}$): Defining the $L^{2}$ linear projection $e = \rho u + \varepsilon$ requires $𝔼[e^{2}] \lt \infty$, giving $\rho = \mathop{\mathrm{cov}}\nolimits(e, u)/\mathop{\mathrm{var}}\nolimits(u) = 𝔼[eu]$ and $𝔼[\varepsilon] = 𝔼[e] - \rho 𝔼[u] = 0$ since $u \sim \mathrm{N}(0, 1)$ (or more generally $𝔼\vert e\vert \lt \infty$ with linear conditional mean $𝔼[e \mid u] = \rho u$). Because $(e, u) \perp X$ and $u \sim \mathrm{N}(0, 1)$, the selection probability $ℙ[S = 1 \mid X = x] = ℙ[u \gt -x'\gamma] = 1 - \Phi(-x'\gamma) = \Phi(x'\gamma) \gt 0$ is strictly positive for every $x \in ℝ^{k}$, so conditioning on $\lbrace S = 1\rbrace$ is everywhere well-defined and $𝔼[e \mid X = x, S = 1] = 𝔼[e \mid u \gt -x'\gamma]$; note also that mutual independence $u \perp \varepsilon$ can be relaxed to mean independence $𝔼[\varepsilon \mid u] = 0$ a.s., since by the law of iterated expectations $𝔼[\varepsilon \mid u \gt -c] = \Phi(c)^{-1}𝔼[𝔼[\varepsilon \mid u]\mathbb{1}\lbrace u \gt -c\rbrace] = 0$. To supply the normal-truncation calculation deferred to `Exercise 27.7`, for $u \sim \mathrm{N}(0, 1)$ and any $c = x'\gamma \in ℝ$, using $\phi'(t) = -t\phi(t)$, $\lim _ {t \to \infty}\phi(t) = 0$, and symmetry $\phi(-c) = \phi(c)$, $1 - \Phi(-c) = \Phi(c)$ (`hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`, `hansen_2022_probabilitystatistics :: Theorem 5.8`), we compute $g(c) = 𝔼[u \mid u \gt -c] = \frac{\int _ {-c}^{\infty}t\phi(t)\thinspace dt}{ℙ[u \gt -c]} = \frac{[-\phi(t)] _ {-c}^{\infty}}{1 - \Phi(-c)} = \frac{\phi(-c)}{\Phi(c)} = \frac{\phi(c)}{\Phi(c)} = \lambda(c)$, completing (27.6). Differentiating (27.6) with respect to $x$ yields the selected-sample marginal effect $\frac{\partial}{\partial x}𝔼[Y \mid X = x, S = 1] = \beta + \rho\lambda'(x'\gamma)\gamma = \beta - \rho\lambda(x'\gamma)(x'\gamma + \lambda(x'\gamma))\gamma$, which can either attenuate or amplify $\beta$ according to the signs of $\rho$ and $\gamma$.

**Note.** The conditioning and projection steps are interwoven with the model assumptions in Section 27.9, and the final normal-truncation evaluation invokes Exercise 27.7. For the step $g(u) = \phi(u)/\Phi(u) = \lambda(u)$ when $u \sim \mathrm{N}(0, 1)$, the text cites Exercise 27.7, which is marked UNVERIFIED (an exercise posed without a solution). Section 27.9 Sample Selection Bias. Source passage: Ch_27/Ch_27.md, lines 343-343, 351-351, 353-369; proof lines 344-348, 353-369; manuscript p. 862-863.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L420-L434). Also: [`result_27_9_sample_selection_cef_normal_meanIndep`](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L543-L573)
