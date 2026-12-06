[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.3

**Depends on:** Definition (5.3 multivariate normal distribution), Definition (5.3 multivariate standard normal distribution), Definition (5.2 standard normal distribution), hansen_2022_probabilitystatistics :: Theorem 5.12, hansen_2022_probabilitystatistics :: Theorem 5.13, hansen_2022_probabilitystatistics :: Theorem 5.15, hansen_2022_probabilitystatistics :: Theorem 5.18, hansen_2022_probabilitystatistics :: Theorem 5.19, hansen_2022_probabilitystatistics :: Theorem 5.23, hansen_2022_probabilitystatistics :: Theorem 5.20, hansen_2022_probabilitystatistics :: Theorem 5.16

**Regime.** Joint normality or independent standard normal and chi-square variables as specified by item. Inverse covariance blocks are positive definite where required.

**Delivers.** Normal moments, independence, affine and quadratic-form laws, Student t ratio, and conditional normal distributions.

**Statement.**
**Theorem 5.3 Properties of the Multivariate Normal Distribution**

1. The expectation and covariance matrix of $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ are $𝔼[X]=\mu$ and $\mathop{\mathrm{var}}\nolimits[X]=\Sigma$.
2. If $(X, Y)$ are multivariate normal, $X$ and $Y$ are uncorrelated if and only if they are independent.
3. If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ and $Y=𝒂+𝑩 X$, then $Y \sim \mathrm{\nobreakspace N}\left(𝒂+𝑩 \mu, 𝑩 \Sigma 𝑩^{\prime}\right)$.
4. If $X \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)$ then $X^{\prime} X \sim \chi _ {k}^{2}$, chi-square with $k$ degrees of freedom.
5. If $X \sim \mathrm{\nobreakspace N}(0, \Sigma)$ with ${\Sigma\gt0}$ then $X^{\prime} \Sigma^{-1} X \sim \chi _ {k}^{2}$ where $k=\mathop{\mathrm{dim}}\nolimits(X)$.
6. If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ with $\Sigma\gt0, r \times r$, then $X^{\prime} \Sigma^{-1} X \sim \chi _ {r}^{2}(\lambda)$ where $\lambda=\mu^{\prime} \Sigma^{-1} \mu$.
7. If $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $Q \sim \chi _ {k}^{2}$ are independent then $Z / \sqrt{Q / k} \sim t _ {k}$, student t with $k$ degrees of freedom.
8. If ( $Y, X$ ) are multivariate normal

$$
    \binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu _ {Y}}{\mu _ {X}},\left(\begin{array}{cc}
    \Sigma _ {Y Y} & \Sigma _ {Y X} \cr
    \Sigma _ {X Y} & \Sigma _ {X X}
    \end{array}\right)\right)
$$

with $\Sigma _ {Y Y}\gt0$ and $\Sigma _ {X X}\gt0$, then the conditional distributions are

$$
    \begin{aligned}
    & Y \mid X \sim \mathrm{\nobreakspace N}\left(\mu _ {Y}+\Sigma _ {Y X} \Sigma _ {X X}^{-1}\left(X-\mu _ {X}\right), \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right) \cr
    & X \mid Y \sim \mathrm{\nobreakspace N}\left(\mu _ {X}+\Sigma _ {X Y} \Sigma _ {Y Y}^{-1}\left(Y-\mu _ {Y}\right), \Sigma _ {X X}-\Sigma _ {X Y} \Sigma _ {Y Y}^{-1} \Sigma _ {Y X}\right) .
    \end{aligned}
$$

**Proof.** Not proved in source. The chapter introduction says: “For detail and mathematical proofs see Chapter 5 of Probability and Statistics for Economists.”

**Note (addendum).** Mathematical completion (omitted proofs of items 1–8): (1) Writing $X = \mu + 𝑪Z$ with $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ and $𝑪𝑪' = \Sigma \ge 0$, $𝔼[Z] = 0$ and $\mathop{\mathrm{var}}\nolimits[Z] = 𝑰 _ {m}$ yield $𝔼[X] = \mu$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝑪𝑰 _ {m}𝑪' = \Sigma$ (`hansen_2022_probabilitystatistics :: Theorem 5.12`). (2) *Joint* normality of $(X', Y')' \in ℝ^{d _ {X}+d _ {Y}}$ is indispensable (counterexample for marginal normality: if $X \sim \mathrm{N}(0, 1)$ and $W \in \lbrace\pm 1\rbrace$ is an independent Rademacher sign, $Y = WX \sim \mathrm{N}(0, 1)$ satisfies $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ yet $\vert Y\vert = \vert X\vert$). If $X \perp Y$, Fubini's theorem gives $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$; conversely, if $(X', Y')' \sim \mathrm{N}(\mu, \Sigma)$ has $\Sigma _ {XY} = 0$ (even when $\Sigma _ {XX} \ge 0$ or $\Sigma _ {YY} \ge 0$ is singular), the joint characteristic function factors as $𝔼[e^{it'X + is'Y}] = \exp(it'\mu _ {X} - \frac{1}{2}t'\Sigma _ {XX}t)\exp(is'\mu _ {Y} - \frac{1}{2}s'\Sigma _ {YY}s) = \varphi _ {X}(t)\varphi _ {Y}(s)$ for all $(t, s)$, proving $X \perp Y$ (`hansen_2022_probabilitystatistics :: Theorem 5.13`). (3) Proved in `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`). (4) For $X \sim \mathrm{N}(0, 𝑰 _ {k})$ ($k \ge 1$) and $t \lt 1/2$, substituting $u = (1 - 2t)^{1/2}x$ ($dx = (1 - 2t)^{-k/2}\thinspace du$) gives $𝔼[e^{t X'X}] = (1 - 2t)^{-k/2}$, the $\chi _ {k}^{2}$ MGF (`hansen_2022_probabilitystatistics :: Theorem 5.18`). (5)–(6) For symmetric ${\Sigma \gt 0}$ ($r \times r$, $r \ge 1$) with nonsingular square root $𝑪 = \Sigma^{1/2}$, item 3 gives $U := 𝑪^{-1}X \sim \mathrm{N}(\mu^{\ast}, 𝑰 _ {r})$ ($\mu^{\ast} = 𝑪^{-1}\mu$, $\Vert\mu^{\ast}\Vert^{2} = \mu'\Sigma^{-1}\mu = \lambda$) and $X'\Sigma^{-1}X = U'U$; if $\mu = 0$, item 4 gives $U'U \sim \chi _ {r}^{2}$ (`hansen_2022_probabilitystatistics :: Theorem 5.19`), while for ${\mu \ne 0}$, an orthogonal matrix $𝑯$ with first column $\mu^{\ast}/\Vert\mu^{\ast}\Vert$ maps $U$ to $V = 𝑯'U \sim \mathrm{N}((\sqrt{\lambda}, 0, \dots, 0)', 𝑰 _ {r})$ so $U'U = V _ {1}^{2} + \sum _ {j=2}^{r}V _ {j}^{2}$ has MGF $(1 - 2t)^{-r/2}\exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$ ($t \lt 1/2$), matching $\chi _ {r}^{2}(\lambda)$ (`hansen_2022_probabilitystatistics :: Theorem 5.22`, `hansen_2022_probabilitystatistics :: Theorem 5.23`). (7) For independent $Z \sim \mathrm{N}(0, 1)$ and $Q \sim \chi _ {k}^{2}$ ($k \gt 0$, $ℙ(Q \gt 0) = 1$), conditioning on $Q$ gives $ℙ(Z/\sqrt{Q/k} \le x) = 𝔼[\Phi(x\sqrt{Q/k})]$; differentiating via dominated convergence ($\vert\phi(x\sqrt{Q/k})\sqrt{Q/k}\vert \le (2\pi k)^{-1/2}Q^{1/2} \in L^{1}$) and integrating against the $\chi _ {k}^{2}$ density yields $\frac{\Gamma((k+1)/2)}{\sqrt{k\pi}\Gamma(k/2)}(1 + x^{2}/k)^{-(k+1)/2}$, the $t _ {k}$ density (`hansen_2022_probabilitystatistics :: Theorem 5.20`). (8) Note that $Y \mid X$ requires only $\Sigma _ {XX} \gt 0$ (and $X \mid Y$ requires only $\Sigma _ {YY} \gt 0$): by item 3, $U := Y - \mu _ {Y} - \Sigma _ {YX}\Sigma _ {XX}^{-1}(X - \mu _ {X})$ and $X$ are jointly normal with $\mathop{\mathrm{cov}}\nolimits(U, X) = 0$ and $\mathop{\mathrm{var}}\nolimits[U] = \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} \ge 0$, so $U \perp X$ by item 2, yielding the stated regular conditional normal law for $Y \mid X$ and symmetrically for $X \mid Y$ (`hansen_2022_probabilitystatistics :: Theorem 5.16`).

**Note.** Section 5.3 Multivariate Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 108-130; manuscript p. 141.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L341-L431). Also: [`theorem_5_3_item_8_of_posDef`](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L433-L456)
