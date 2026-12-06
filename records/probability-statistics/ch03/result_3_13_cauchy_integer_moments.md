[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.13 Cauchy integer moments)

**Depends on:** Definition (3.13 Cauchy distribution), Definition (3.12 normal distribution)

**Regime.** One Cauchy variable.

**Delivers.** Tail comparison and nonexistence of positive integer moments.

**Statement.**
The density is bell-shaped but with thicker tails than the normal. An interesting feature is that it has no finite integer moments.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Cauchy tail decay and moment nonexistence): For $f(x) = \frac{1}{\pi(1+x^{2})}$, $f(-x) = f(x)$ and $f'(x) = -\frac{2x}{\pi(1+x^{2})^{2}}$ give a symmetric unimodal bell shape around ${0}$, while $f(x) \sim \frac{1}{\pi x^{2}}$ and $\lim _ {\lambda \to \infty} \lambda ℙ[X \gt \lambda] = \frac{1}{\pi}$ (Samorodnitsky and Taqqu (1994, Property 1.2.15)) decay only algebraically, so $\lim _ {\vert x\vert \to \infty} \frac{\phi _ {\sigma}(x-\mu)}{f(x)} = 0$ for every normal density $\phi _ {\sigma}(x-\mu)$. For $X$ Cauchy, the half-line integrals in Definition 2.23 satisfy $\int _ {0}^{\infty} x f(x)\thinspace dx = -\int _ {-\infty}^{0} x f(x)\thinspace dx = \lim _ {M \to \infty} \frac{1}{2\pi}\log(1 + M^{2}) = +\infty$; in Lebesgue integration, $𝔼[X]$ is therefore undefined ($\infty - \infty$, even though the symmetric Cauchy principal value $\lim _ {M \to \infty} \int _ {-M}^{M} xf(x)\thinspace dx = 0$ exists). More generally, for every real $p \ge 1$, $\vert x\vert^{p} \ge \vert x\vert$ on $\lbrace\vert x\vert \ge 1\rbrace$ gives $𝔼[\vert X\vert^{p}] \ge \frac{2}{\pi}\int _ {1}^{\infty} \frac{x}{1+x^{2}}\thinspace dx = +\infty$, so no positive integer moment $𝔼[X^{k}]$ ($k \ge 1$) is finite: odd integer moments are undefined ($\infty - \infty$), even integer moments equal $+\infty$, fractional absolute moments $𝔼[\vert X\vert^{p}] = \frac{1}{\pi}\int _ {0}^{1} u^{(1-p)/2-1}(1-u)^{(1+p)/2-1}\thinspace du = \frac{1}{\pi}\Gamma(\frac{1-p}{2})\Gamma(\frac{1+p}{2}) = \sec(\frac{\pi p}{2})$ (via $u = (1+x^{2})^{-1}$ and Euler's reflection formula) are finite if and only if $-1 \lt p \lt 1$ (Samorodnitsky and Taqqu (1994, Property 1.2.16); the ${0}$-th moment $𝔼[X^{0}] = 1$ trivially exists), and $M _ {X}(t) = +\infty$ for all $t \ne 0$. Moreover, ${1}$-stability implies that for i.i.d. Cauchy draws $X _ {1}, \dots, X _ {n}$, $\bar{X} _ {n} = \frac{1}{n}\sum _ {i=1}^{n} X _ {i} \stackrel{d}{=} X _ {1}$ (Samorodnitsky and Taqqu (1994, Property 1.2.1) and Samorodnitsky and Taqqu (1994, Corollary 1.2.9)), so the sample mean fails to concentrate as $n \to \infty$.

**Note.** Section 3.13 Cauchy Distribution. Source passage: Ch_03/Ch_03.md, lines 304-304; manuscript p. 62.

**Note (references).** (1) Samorodnitsky, G. and Taqqu, M.S. (1994). "Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance." Stochastic Modeling. Chapman & Hall, New York. · ISBN 0-412-05171-0

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L408-L452)
