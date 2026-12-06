[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Result (5.2 standard normal symmetry)

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function)

**Regime.** Standard normal distribution. No moment condition.

**Delivers.** Reflection identities for the density and distribution function.

**Statement.**
Thus $\phi(x)=\phi(-x)$ and $\Phi(x)=1-\Phi(-x)$.

**Proof.**
The standard normal density $\phi(x)$ is symmetric about 0.

**Note (addendum).** Mathematical completion: First, $(-x)^{2} = x^{2}$ for all $x \in ℝ$, so $\phi(-x) = (2\pi)^{-1/2}\exp(-(-x)^{2}/2) = \phi(x)$ (and hence $-Z \sim \mathrm{N}(0, 1)$ whenever $Z \sim \mathrm{N}(0, 1){}$). Second, for the omitted CDF identity, substituting $v = -u$ ($d u = -d v$) into $\Phi(-x) = \int _ {-\infty}^{-x}\phi(u)\thinspace du$ and using $\phi(-v) = \phi(v)$ together with `Theorem 5.1` yields $\Phi(-x) = \int _ {x}^{\infty}\phi(-v)\thinspace dv = \int _ {x}^{\infty}\phi(v)\thinspace dv = \int _ {-\infty}^{\infty}\phi(v)\thinspace dv - \int _ {-\infty}^{x}\phi(v)\thinspace dv = 1 - \Phi(x)$, whence $\Phi(x) = 1 - \Phi(-x)$ for all $x \in ℝ$ (in particular $\Phi(0) = 1/2$, and applying $\Phi^{-1}$ to $\Phi(-\Phi^{-1}(p)) = 1 - p$ gives quantile antisymmetry $\Phi^{-1}(1 - p) = -\Phi^{-1}(p)$ for all $p \in (0, 1){}$).

**Note.** The preceding sentence identifies symmetry of the density about zero. Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 32-32; proof lines 31-31; manuscript p. 113.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L66-L91)
