[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.6 Poisson moments)

**Depends on:** Definition (3.6 Poisson distribution)

**Regime.** One Poisson count with ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\lambda \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\lambda .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Poisson moments, MGF, and convolution): For ${\lambda \gt 0}$, all series below have nonnegative terms (Bass (2024, Proposition 7.6)). Re-indexing with $j = x - 1$ gives $𝔼[X] = \sum _ {x=1}^{\infty} x\frac{e^{-\lambda}\lambda^{x}}{x!} = \lambda e^{-\lambda}\sum _ {j=0}^{\infty} \frac{\lambda^{j}}{j!} = \lambda e^{-\lambda}e^{\lambda} = \lambda$. Similarly, re-indexing with $j = x - 2$ gives the second factorial moment $𝔼[X(X-1)] = \sum _ {x=2}^{\infty} x(x-1)\frac{e^{-\lambda}\lambda^{x}}{x!} = \lambda^{2}e^{-\lambda}\sum _ {j=0}^{\infty} \frac{\lambda^{j}}{j!} = \lambda^{2}$ (more generally, $𝔼[X(X-1)\cdots(X-k+1)] = \lambda^{k}$ for every integer $k \ge 1$), so $𝔼[X^{2}] = 𝔼[X(X-1)] + 𝔼[X] = \lambda^{2} + \lambda$ and $\mathop{\mathrm{var}}\nolimits[X] = (\lambda^{2} + \lambda) - \lambda^{2} = \lambda$ (equidispersion $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X]$). For every $t \in ℝ$, Definition 2.21 gives $M _ {X}(t) = \sum _ {x=0}^{\infty} e^{tx}\frac{e^{-\lambda}\lambda^{x}}{x!} = e^{-\lambda}\sum _ {x=0}^{\infty} \frac{(\lambda e^{t})^{x}}{x!} = \exp(\lambda(e^{t} - 1)) \lt \infty$, with cumulant generating function $\log M _ {X}(t) = \lambda(e^{t} - 1) = \sum _ {k=1}^{\infty} \lambda\frac{t^{k}}{k!}$ (`Definition (2.24 cumulant generating function)`, so every cumulant equals $\lambda$); consequently, by `Result (2.23 MGF characterizes the distribution)`, independent $X _ {1} \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda _ {1})$ and $X _ {2} \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda _ {2})$ satisfy $X _ {1} + X _ {2} \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda _ {1} + \lambda _ {2})$.

**Note.** Section 3.6 Poisson Distribution. Source passage: Ch_03/Ch_03.md, lines 145-150; manuscript p. 58.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L296-L318)
