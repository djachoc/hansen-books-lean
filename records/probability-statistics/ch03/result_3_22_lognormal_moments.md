[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.22 lognormal moments)

**Depends on:** Definition (3.22 lognormal distribution)

**Regime.** One lognormal variable with $\theta\in ℝ$ and $v\gt0$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\exp (\theta+v / 2) \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\exp (2 \theta+2 v)-\exp (2 \theta+v) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of lognormal moments and MGF nonexistence): Representing $X = \exp(Y)$ with $Y \sim \mathrm{N}(\theta, v)$ ($\theta \in ℝ, v \gt 0$) as in `Definition (3.22 lognormal distribution)`, for every $p \in ℝ$ `Result (3.12 normal moments)` gives $𝔼[X^{p}] = 𝔼[e^{pY}] = M _ {Y}(p) = \exp(p\theta + \frac{1}{2}p^{2}v) \lt \infty$. Setting $p = 1$ and $p = 2$ yields $𝔼[X] = \exp(\theta + v/2) \gt e^{\theta}$ (strict Jensen inequality since $v \gt 0$) and $𝔼[X^{2}] = \exp(2\theta + 2v)$, whence $\mathop{\mathrm{var}}\nolimits[X] = \exp(2\theta + 2v) - \exp(2\theta + v) = \exp(2\theta + v)(e^{v} - 1)$. Although all real moments $𝔼[X^{p}]$ are finite, for every $t \gt 0$ we have $t e^{y} - \frac{(y-\theta)^{2}}{2v} \to +\infty$ as $y \to +\infty$, so $M _ {X}(t) = \int _ {-\infty}^{\infty} (2\pi v)^{-1/2}\exp(te^{y} - \frac{(y-\theta)^{2}}{2v})\thinspace dy = +\infty$ for all $t \gt 0$ (while $M _ {X}(t) \le 1 \lt \infty$ for $t \le 0$). Moreover, the lognormal law is not uniquely determined by its integer moments (Heyde (1963)): for ${\vert\epsilon\vert \le 1}$, $g _ {\epsilon}(x) := f(x \mid 0, 1)[1 + \epsilon\sin(2\pi\log x)]$ ($x \gt 0$) is a distinct density for ${\epsilon \ne 0}$, yet substituting $u = \log x - k$ gives $\int _ {0}^{\infty} x^{k}f(x \mid 0, 1)\sin(2\pi\log x)\thinspace dx = \frac{e^{k^{2}/2}}{\sqrt{2\pi}}\int _ {-\infty}^{\infty} e^{-u^{2}/2}\sin(2\pi(u+k))\thinspace du = 0$ for every $k \in ℤ$ by oddness.

**Note.** Section 3.22 Lognormal Distribution. Source passage: Ch_03/Ch_03.md, lines 555-560; manuscript p. 66.

**Note (references).** (1) Heyde, C. C. (1963): “On a property of the lognormal distribution,” *Journal of the Royal Statistical Society: Series B*, 25, 392-393. · [DOI 10.1111/j.2517-6161.1963.tb00521.x](https://doi.org/10.1111/j.2517-6161.1963.tb00521.x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L805-L840)
