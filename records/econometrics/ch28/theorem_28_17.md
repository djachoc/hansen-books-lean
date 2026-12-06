[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.17

**Depends on:** Definition (28.32 non-central chi-square density expansion), Theorem 28.16

**Regime.** Multivariate normal vector $X\sim\mathrm{N}(\theta,𝑰 _ K)$ with $\lambda=\theta'\theta$ and measurable function $h(u)$ for which the expectations exist (Bock 1975, Theorems A and B).

**Delivers.** Non-central chi-square moment identities $𝔼[Xh(X'X)]=\theta 𝔼[h(Q _ {K+2})]$ and $𝔼[X'Xh(X'X)]=K𝔼[h(Q _ {K+2})]+\lambda 𝔼[h(Q _ {K+4})]$ where $Q _ r\sim\chi _ r^2(\lambda)$.

**Statement.**
**Theorem 28.17** If $X \sim \mathrm{\nobreakspace N}\left(\theta, 𝑰 _ {K}\right)$ then for any function $h(u)$

$$
    \begin{aligned}
    𝔼\left[X h\left(X^{\prime} X\right)\right] & =\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]  \qquad (28.38)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[X^{\prime} X h\left(X^{\prime} X\right)\right] & =K 𝔼\left[h\left(Q _ {K+2}\right)\right]+\lambda 𝔼\left[h\left(Q _ {K+4}\right)\right] \qquad (28.39)
    \end{aligned}
$$

where $\lambda=\theta^{\prime} \theta$ and $Q _ {r} \sim \chi _ {r}^{2}(\lambda)$, a non-central chi-square random variable with $r$ degrees of freedom and non-centrality parameter $\lambda$.

**Referenced equations:**

$$
    f _ {K}(x, \lambda)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {K+2 i}(x) \qquad (28.37)
$$

**Proof.**
To show (28.38) we first show that for $Z \sim \mathrm{\nobreakspace N}(\mu, 1)$ then for any function $g(u)$

$$
    𝔼\left[Z g\left(Z^{2}\right)\right]=\mu 𝔼\left[g\left(Q _ {3}\right)\right] . \qquad (28.40)
$$

Assume ${\mu\gt0}$. Using the change-of-variables $y=x^{2}$

$$
    \begin{aligned}
    𝔼\left[Z g\left(Z^{2}\right)\right] & =\int _ {-\infty}^{\infty} \frac{x}{\sqrt{2 \pi}} g\left(x^{2}\right) \exp \left(-\frac{1}{2}(x-\mu)^{2}\right) d x \cr
    & =\int _ {0}^{\infty} \frac{y}{2 \sqrt{2 \pi}} e^{-\left(y+\mu^{2}\right) / 2}\left(e^{\sqrt{y} \mu}-e^{-\sqrt{y} \mu}\right) g(y) d y . \qquad (28.41)
    \end{aligned}
$$

By expansion and Legendre's duplication formula

$$
    e^{x}-e^{-x}=2 \sum _ {i=0}^{\infty} \frac{x^{1+2 i}}{(1+2 i)!}=\sqrt{\pi} x \sum _ {i=0}^{\infty} \frac{\left(x^{2} / 2\right)^{i}}{2^{i} i!\Gamma(i+3 / 2)} .
$$

Then (28.41) equals

$$
    \mu \int _ {0}^{\infty} y e^{-\left(y+\mu^{2}\right) / 2} \sum _ {i=0}^{\infty} \frac{\left(\mu^{2} / 2\right)^{i} y^{i+1 / 2}}{2^{3 / 2+i} i!\Gamma(i+3 / 2)} g(y) d y=\mu \int _ {0}^{\infty} y f _ {3}\left(y, \mu^{2}\right) g(y) d y=\mu 𝔼\left[g\left(Q _ {3}\right)\right]
$$

where $f _ {3}(y, \lambda)$ is the non-central chi-square density (28.37) with 3 degrees of freedom. This is (28.40).

Take the $j^{t h}$ row of (28.38). Write $X^{\prime} X=X _ {j}^{2}+J$, where $X _ {j} \sim \mathrm{\nobreakspace N}\left(\theta _ {j}, 1\right)$ and $J \sim \chi _ {K-1}^{2}\left(\lambda-\theta _ {j}^{2}\right)$ are independent. Setting $g(u)=h(u+J)$ and using (28.41)

$$
    \begin{aligned}
    𝔼\left[X _ {j} h\left(X^{\prime} X\right)\right] & =𝔼\left[X _ {j} h\left(X _ {j}^{2}+J\right)\right] \cr
    & =𝔼\left[𝔼\left[X _ {j} g\left(X _ {j}^{2}\right) \mid J\right]\right] \cr
    & =𝔼\left[\theta _ {j} 𝔼\left[g\left(Q _ {3}\right) \mid J\right]\right] \cr
    & =\theta _ {j} 𝔼\left[h\left(Q _ {3}+J\right)\right] \cr
    & =\theta _ {j} 𝔼\left[h\left(Q _ {K+2}\right)\right]
    \end{aligned}
$$

which is (28.38). The final equality uses the fact that $Q _ {3}+J \sim Q _ {K+2}$.

Observe that $X^{\prime} X$ has density $f _ {K}(x, \lambda)$. Using Theorem 28.16

$$
    \begin{aligned}
    𝔼\left[X^{\prime} X\left(X^{\prime} X\right)\right] & =\int _ {0}^{\infty} x h(x) f _ {K}(x, \lambda) d x \cr
    & =K \int _ {0}^{\infty} h(x) f _ {K+2}(x, \lambda) d x+\lambda \int _ {0}^{\infty} h(x) f _ {K+4}(x, \lambda) d x \cr
    & =K 𝔼\left[h\left(Q _ {K+2}\right)\right]+\lambda 𝔼\left[h\left(Q _ {K+4}\right)\right]
    \end{aligned}
$$

which is (28.39).

**Note (printed slip).** In (28.41) and the display evaluating (28.41), an extraneous factor $y$ appears in the integrand: under $y=x^2$ ($x=\pm\sqrt{y}$, $dx=\frac{dy}{2\sqrt{y}}$), $x\thinspace dx=\pm\frac{1}{2}dy$, so $\frac{y}{2\sqrt{2\pi}}$ and $y f _ 3(y,\mu^2)$ should read $\frac{1}{2\sqrt{2\pi}}$ and $f _ 3(y,\mu^2)$.

**Note (printed slip).** In the multivariate step for (28.38), the text cites (28.41) where the univariate identity (28.40) is meant; in the final display for (28.39), the left-hand side prints $𝔼[X'X(X'X)]$ with the function symbol $h$ omitted (read $𝔼[X'X h(X'X)]$).

**Note (addendum).** Mathematical completion (exact integrability hypotheses, omitted ${\mu \le 0}$ and $K = 1$ cases, and Fubini justification for Bock (1975, Theorems A and B)): Complementing the printed-slip notes: (1) *Exact hypotheses*: Assume $K \ge 1$ and $h : [0, \infty) \to ℝ$ is Borel measurable. Identity (28.39) holds in $[0, \infty]$ for every nonnegative Borel $h \ge 0$ by Tonelli's theorem, and in $ℝ$ whenever $𝔼[X^{\prime}X\vert h(X^{\prime}X)\vert] \lt \infty$ ($\iff 𝔼\vert h(Q _ {K+2})\vert \lt \infty$ and $\lambda 𝔼\vert h(Q _ {K+4})\vert \lt \infty$); identity (28.38) holds whenever $𝔼[\Vert X\Vert\thinspace\vert h(X^{\prime}X)\vert] \lt \infty$ and $𝔼\vert h(Q _ {K+2})\vert \lt \infty$ (note that by Cauchy–Schwarz and (28.39) applied to $\vert h\vert$, $𝔼[X^{\prime}X\vert h(X^{\prime}X)\vert] \lt \infty$ and $𝔼\vert h(X^{\prime}X)\vert \lt \infty$—i.e. $𝔼[(1 + X^{\prime}X)\vert h(X^{\prime}X)\vert] \lt \infty$—suffices for both (28.38) and (28.39) simultaneously). (2) *Omitted* $\mu = 0$ *and* ${\mu \lt 0}$ *cases in (28.40)*: The printed proof assumes ${\mu \gt 0}$. When $\mu = 0$, $Z \sim \mathrm{N}(0, 1)$ satisfies $-Z \stackrel{d}{=} Z$, so for $Zg(Z^{2}) \in L^{1}$ oddness gives $𝔼[Zg(Z^{2})] = -𝔼[Zg(Z^{2})] = 0 = 0\cdot 𝔼[g(Q _ {3})]$; when ${\mu \lt 0}$, setting $\widetilde{Z} := -Z \sim \mathrm{N}(-\mu, 1)$ with $-\mu \gt 0$ and applying the ${\mu \gt 0}$ case gives $𝔼[Zg(Z^{2})] = -𝔼[\widetilde{Z}g(\widetilde{Z}^{2})] = -(-\mu)𝔼[g(Q _ {3})] = \mu 𝔼[g(Q _ {3})]$ since $(-\mu)^{2} = \mu^{2}$. (3) *Duplication formula and Fubini interchange for* ${\mu \gt 0}$: Legendre's duplication identity $(2i + 1)! = \frac{2^{2i+1}}{\sqrt{\pi}}i!\Gamma(i + \frac{3}{2})$ (`hansen_2022_probabilitystatistics :: Theorem A.28`) yields $\frac{2x^{2i+1}}{(2i + 1)!} = \sqrt{\pi}x\frac{(x^{2}/2)^{i}}{2^{i}i!\Gamma(i + 3/2)}$; with $x = \sqrt{y}\mu \gt 0$ (and the extraneous factor $y$ removed per the printed-slip note), summing the moduli of the series terms before integrating gives $\int _ {0}^{\infty}\frac{1}{2\sqrt{2\pi}}e^{-(y + \mu^{2})/2}(e^{\sqrt{y}\mu} + e^{-\sqrt{y}\mu})\vert g(y)\vert\thinspace dy = 𝔼[\vert Z\vert\thinspace\vert g(Z^{2})\vert] \lt \infty$, justifying Fubini's theorem to interchange $\int _ {0}^{\infty}$ and $\sum _ {i=0}^{\infty}$. (4) *Multivariate reduction*: For $K = 1$, (28.38) is (28.40) directly ($J \equiv 0$); for $K \ge 2$, $X _ {1}, \dots, X _ {K}$ are independent (`Theorem 5.3`), so $X _ {j} \perp J := \sum _ {\ell \ne j}X _ {\ell}^{2} \sim \chi _ {K-1}^{2}(\lambda - \theta _ {j}^{2})$, and representing independent $Q _ {3} = \Vert W _ {1}\Vert^{2}$ ($W _ {1} \sim \mathrm{N}((\theta _ {j}, 0, 0)^{\prime}, 𝑰 _ {3}){}$) and $J = \Vert W _ {2}\Vert^{2}$ ($W _ {2} \sim \mathrm{N}(\theta _ {-j}, 𝑰 _ {K-1}){}$) proves $Q _ {3} + J = \Vert(W _ {1}^{\prime}, W _ {2}^{\prime})^{\prime}\Vert^{2} \sim \chi _ {K+2}^{2}(\lambda)$.

**Note.** Section 28.32 Technical Proofs. Source passage: Ch_28/Ch_28.md, lines 1846-1860; proof lines 1862-1915; manuscript p. 918.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/NoncentralMoments.lean#L351-L413). Also: [`theorem_28_17_radial`](../../../lean/Hansen_METRICS/Ch28/NoncentralMoments.lean#L415-L435)
