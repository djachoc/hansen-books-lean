[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.38 worst-case local-to-zero t-statistic distribution and noncentral chi-square tail probability)

**Depends on:** Definition (12.35 scalar homoskedastic model under complete identification failure), Definition (12.36 Staiger-Stock local-to-zero weak instrument specification), Theorem 12.18

**Regime.** i.i.d. scalar homoskedastic IV model (12.69)-(12.70) under local-to-zero first stage Gamma = n^{-1/2} mu

**Delivers.** worst-case (rho = 1) t-statistic representation S_1 = xi &#124;1 + xi/mu&#124; in (12.83), exact noncentral chi^2_1(mu^2/4) tail formula (12.84), and size-distortion threshold tau^2 = 1.70 for maximal size r = 0.15

**Statement.**
Can we use the distribution $S$ for inference on $\beta$ ? The distribution depends on two unknown parameters and neither is consistently estimable. This means we cannot use the distribution in (12.82) with $\rho$ and $\mu$ replaced with estimates. To eliminate the dependence on $\rho$ one possibility is to use the "worst case" value which turns out to be $\rho=1$. By worst-case we mean the value which causes the greatest distortion away from normal critical values. Setting $\rho=1$ we have the considerable simplification

$$
    S=S _ {1}=\xi\left\vert1+\frac{\xi}{\mu}\right\vert \qquad (12.83)
$$

where $\xi \sim \mathrm{N}(0,1)$. When the model is strongly identified (so $\vert\mu\vert$ is very large) then $S _ {1} \approx \xi$ is standard normal, consistent with classical theory. However when $\vert\mu\vert$ is very small (but non-zero) $\left\vert S _ {1}\right\vert \approx \xi^{2} / \mu$ (in the sense that this term dominates), which is a scaled $\chi _ {1}^{2}$ and quite far from normal. As ${\vert\mu\vert \rightarrow 0}$ we find the extreme case $\left\vert S _ {1}\right\vert \rightarrow _ {p} \infty$.

$$
    \begin{aligned}
    ℙ\left[\left\vert S _ {1}\right\vert \geq x\right] & =ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \geq \frac{\mu^{2}}{4}+x \mu\right]+ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \leq \frac{\mu^{2}}{4}-x \mu\right] \cr
    & =1-G\left(\frac{\mu^{2}}{4}+x \mu, \frac{\mu^{2}}{4}\right)+G\left(\frac{\mu^{2}}{4}-x \mu, \frac{\mu^{2}}{4}\right) \qquad (12.84)
    \end{aligned}
$$

where $G(u, \lambda)$ is the distribution function of $\chi _ {1}^{2}(\lambda)$. Hence the desired threshold $\tau^{2}$ solves

$$
    1-G\left(\frac{\tau^{2}}{4}+1.96 \tau, \frac{\tau^{2}}{4}\right)+G\left(\frac{\tau^{2}}{4}-1.96 \tau, \frac{\tau^{2}}{4}\right)=r
$$

**Referenced equations:**

$$
    \begin{aligned}
    & Y=X \beta+e  \qquad (12.69)\cr
    & X=Z \gamma+u
    \end{aligned}
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\left.\binom{e}{u} \right\rvert\thinspace Z\right]=\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right) . \qquad (12.70)
$$

**Proof.**
While the theory in Stock and Yogo allows for an arbitrary number of exogenous regressors and instruments, for the sake of clear exposition we will focus on the very simple case of no included exogenous variables ( $k _ {1}=0$ ) and just one exogenous instrument ( $\ell _ {2}=1$ ) which is model (12.69) from Section 12.35.

$$
    \begin{aligned}
    & Y=X \beta+e \cr
    & X=Z \Gamma+u .
    \end{aligned}
$$

Furthermore, as in Section 12.35 we assume conditional homoskedasticity and normalize the variances as in (12.70). Since the model is just-identified the 2SLS, LIML, and IV estimators are all equivalent.

The question of primary interest is to determine conditions on the reduced form under which the IV estimator of the structural equation is well behaved, and secondly, what statistical tests can be used to learn if these conditions are satisfied. As in Section 12.36 we assume that the reduced form coefficient $\Gamma$ is **local-to-zero**, specifically $\Gamma=n^{-1 / 2} \mu$. The asymptotic distribution of the IV estimator is presented in Theorem 12.18. Given the simplifying assumptions the result is

$$
    \widehat{\beta} _ {\mathrm{iv}}-\beta \underset{d}{\longrightarrow} \frac{\xi _ {e}}{\mu+\xi _ {2}}
$$

where $\left(\xi _ {e}, \xi _ {2}\right)$ are bivariate normal. For inference we also examine the behavior of the classical (homoskedastic) t-statistic for the IV estimator. Note

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i} \widehat{\beta} _ {\mathrm{iv}}\right)^{2} \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2}-\frac{2}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)+\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)^{2} \cr
    & \xrightarrow[d]{ } 1-2 \rho \frac{\xi _ {e}}{\mu+\xi _ {2}}+\left(\frac{\xi _ {e}}{\mu+\xi _ {2}}\right)^{2} .
    \end{aligned}
$$

Thus

$$
    T=\frac{\widehat{\beta} _ {\mathrm{iv}}-\beta}{\sqrt{\widehat{\sigma}^{2} \sum _ {i=1}^{n} z _ {i}^{2}} /\left\vert\sum _ {i=1}^{n} z _ {i} x _ {i}\right\vert} \underset{d}{\longrightarrow} \frac{\xi _ {1}}{\sqrt{1-2 \rho \frac{\xi _ {1}}{\mu+\xi _ {2}}+\left(\frac{\xi _ {1}}{\mu+\xi _ {2}}\right)^{2}}} \stackrel{\text{def}}{=} S . \qquad (12.82)
$$

In general, $S$ is non-normal and its distribution depends on the parameters $\rho$ and $\mu$.

The first step is to use the distribution (12.82) to determine the threshold $\tau^{2}$. Formally, the goal is to find the value of $\tau^{2}=\mu^{2}$ at which the asymptotic size of a nominal 5\% test is actually a given $r$ (e.g. $r=0.15)$, thus $ℙ\left[\left\vert S _ {1}\right\vert \geq 1.96\right] \leq r$. By some algebra and the quadratic formula the event $\vert\xi(1+\xi / \mu)\vert\lt x$ is the same as

$$
    \frac{\mu^{2}}{4}-x \mu\lt\left(\xi+\frac{\mu}{2}\right)^{2}\lt\frac{\mu^{2}}{4}+x \mu .
$$

The random variable between the inequalities is distributed $\chi _ {1}^{2}\left(\mu^{2} / 4\right)$, a noncentral chi-square with one degree of freedom and noncentrality parameter $\mu^{2} / 4$. Thus

or effectively

$$
    G\left(\frac{\tau^{2}}{4}+1.96 \tau, \frac{\tau^{2}}{4}\right)=1-r
$$

because $\tau^{2} / 4-1.96 \tau\lt0$ for relevant values of $\tau$. The numerical solution (computed with the non-central chi-square distribution function, e.g. `ncx2cdf` in MATLAB) is $\tau^{2}=1.70$ when $r=0.15$. (That is, the command

```matlab
ncx2cdf(1.7/4 + 1.96 * sqrt(1.7), 1, 1.7/4)
```

yields the answer `0.8500`. Stock and Yogo (2005) approximate the same calculation using simulation methods and report $\tau^{2}=1.82$.)

This calculation means that if the reduced form satisfies $\mu^{2} \geq 1.7$, or equivalently if $\Gamma^{2} \geq 1.7 / n$, then the asymptotic size of a nominal 5\% test on the structural parameter is no larger than 15\%.

To summarize the Stock-Yogo first step, we calculate the minimum value $\tau^{2}$ for $\mu^{2}$ sufficient to ensure that the asymptotic size of a nominal 5\% t-test does not exceed $r$, and find that $\tau^{2}=1.70$ for $r=0.15$.

**Note (printed slip).** In the derivation, equation (12.82) prints lowercase $z _ i^2$ and $z _ i x _ i$ in place of $Z _ i^2$ and $Z _ i X _ i$, writes $\xi _ 1$ in place of $\xi _ e$, and omits $\mathop{\mathrm{sgn}}\nolimits(\mu + \xi _ 2)$ in the numerator (which affects the sign of $S$ when $\mu + \xi _ 2 \lt 0$, though not $\vert S\vert$ or $\vert S _ 1\vert$ in (12.84)).

**Note (addendum).** Mathematical completion: Complete algebraic verification of (12.82)–(12.84) for all $\mu \in ℝ \setminus \lbrace0\rbrace$ and $x \gt 0$ (Staiger and Stock (1997, Section 3.C); Stock and Yogo (2005, Lemma 2)): (1) *Exact sign-preserving derivation of (12.82)–(12.83)*: Under the triangular array $X _ {ni} = n^{-1/2}\mu Z _ {i} + u _ {i}$, $Y _ {ni} = X _ {ni}\beta + e _ {i}$ with i.i.d. $(e _ {i}, u _ {i}, Z _ {i})$ satisfying $𝔼[(e _ {i}, u _ {i})^{\prime} \mid Z _ {i}] = 0$, (12.70), and $𝔼[Z _ {i}^{2}] = 1$, `Theorem 12.18` gives $(n^{-1/2}\sum _ {i=1}^{n}Z _ {i}e _ {i}, n^{-1/2}\sum _ {i=1}^{n}Z _ {i}X _ {ni})^{\prime} \xrightarrow{d} (\xi _ {e}, \mu + \xi _ {2})^{\prime}$ with $\mathop{\mathrm{Var}}\nolimits(\xi _ {e}) = \mathop{\mathrm{Var}}\nolimits(\xi _ {2}) = 1$, $\mathop{\mathrm{Cov}}\nolimits(\xi _ {e}, \xi _ {2}) = \rho$, and $\widehat{\beta} _ {\mathrm{iv}} - \beta \xrightarrow{d} \frac{\xi _ {e}}{\mu + \xi _ {2}}$. Multiplying numerator and denominator of $T$ by $n^{-1/2}$ gives $T \xrightarrow{d} S(\rho, \mu) := \frac{\xi _ {e}\mathop{\mathrm{sgn}}\nolimits(\mu + \xi _ {2})}{\sqrt{1 - 2\rho\frac{\xi _ {e}}{\mu + \xi _ {2}} + (\frac{\xi _ {e}}{\mu + \xi _ {2}})^{2}}}$. At $\rho = 1$, $\mathop{\mathrm{Var}}\nolimits(\xi _ {e} - \xi _ {2}) = 0 \implies \xi _ {e} = \xi _ {2} =: \xi \sim \mathrm{N}(0, 1)$ $ℙ$-a.s., so the radicand simplifies to $(1 - \frac{\xi}{\mu + \xi})^{2} = \frac{\mu^{2}}{(\mu + \xi)^{2}}$, giving $\sqrt{\cdots} = \frac{\vert\mu\vert}{\vert\mu + \xi\vert}$ and $S(1, \mu) = \frac{\xi\mathop{\mathrm{sgn}}\nolimits(\mu + \xi)\vert\mu + \xi\vert}{\vert\mu\vert} = \frac{\xi(\mu + \xi)}{\vert\mu\vert}$, whose absolute value $\vert S(1, \mu)\vert = \vert\xi\vert\cdot\vert1 + \xi/\mu\vert = \vert S _ {1}\vert$ matches (12.83) identically! (By symmetry $(-\xi) \stackrel{d}{=} \xi$, $\rho = -1$ gives the identical distribution for $\vert S(-1, \mu)\vert$, and for $x \ge 1$—such as $x = z _ {0.975} \approx 1.96$—Stock and Yogo (2005, Lemma 2) prove $\sup _ {\vert\rho\vert \le 1}ℙ(\vert S(\rho, \mu)\vert \ge x) = ℙ(\vert S _ {1}\vert \ge x)$ because $\vert\rho\vert = 1$ maximizes the probability that the estimated variance $\widehat{\sigma}^{2}$ collapses near $\mu + \xi _ {2} \approx 0$.) (2) *Sign-invariant form of (12.84)*: Replacing $\mu$ by ${\vert\mu\vert \gt 0}$ (since $\xi(1 + \xi/\mu) \stackrel{d}{=} (-\xi)(1 - \xi/\mu) = -\xi(1 + \xi/(-\mu))$ shows the law of $\vert S _ {1}\vert$ depends only on $\mu^{2}$! Notice that if ${\mu \lt 0}$ is plugged literally into $\frac{\mu^{2}}{4} + x\mu$ in (12.84), the upper and lower thresholds swap!), for any $x \gt 0$, $\vert S _ {1}\vert \lt x \iff \vert\xi^{2} + \vert\mu\vert\xi\vert \lt x\vert\mu\vert \iff -x\vert\mu\vert \lt \xi^{2} + \vert\mu\vert\xi \lt x\vert\mu\vert$. Completing the square by adding $\mu^{2}/4$ throughout gives $\frac{\mu^{2}}{4} - x\vert\mu\vert \lt (\xi + \frac{\vert\mu\vert}{2})^{2} \lt \frac{\mu^{2}}{4} + x\vert\mu\vert$. Since $\xi + \frac{\vert\mu\vert}{2} \sim \mathrm{N}(\frac{\vert\mu\vert}{2}, 1)$, its square $W := (\xi + \frac{\vert\mu\vert}{2})^{2} \sim \chi _ {1}^{2}(\frac{\mu^{2}}{4})$ (`Section 5.3`), proving $ℙ(\vert S _ {1}\vert \ge x) = 1 - G(\frac{\mu^{2}}{4} + x\vert\mu\vert, \frac{\mu^{2}}{4}) + G(\frac{\mu^{2}}{4} - x\vert\mu\vert, \frac{\mu^{2}}{4})$ (with $G(u, \lambda) = 0$ for $u \le 0$). At $x = 1.96$, the lower threshold $\frac{\tau^{2}}{4} - 1.96\vert\tau\vert$ is nonpositive whenever $\vert\tau\vert \le 4(1.96) = 7.84$ ($\tau^{2} \le 61.4656$), which holds with wide margin at the exact root $\tau^{2} \approx 1.703$ of $1 - G(\frac{\tau^{2}}{4} + 1.96\tau, \frac{\tau^{2}}{4}) = 0.15$.

**Note.** Section 12.38 derives the local-to-zero $t$-statistic limit (12.82), sets $\rho = 1$ to obtain (12.83), applies the quadratic-inequality transformation to obtain (12.84), and solves numerically for $\tau^2 = 1.70$. Footnote 1 on this passage defines the 'nominal size' of a test as its intended asymptotic rejection probability under strong instruments. Section 12.38 Testing for Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 3014-3020, 3036-3047; proof lines 2979-3012, 3028-3034, 3049-3065; manuscript p. 394-395.

**Note (references).** (1) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753) (2) Stock, James H. and Motohiro Yogo (2005): “Testing for weak instruments in linear IV regression,” in Donald W. K. Andrews and James H. Stock (editors), *Identification and Inference for Econometric Models: Essays in Honor of Thomas Rothenberg*, 80-108, Cambridge University Press. · [DOI 10.1017/cbo9780511614491.006](https://doi.org/10.1017/cbo9780511614491.006)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LATEAndWeakInstruments.lean#L187-L338)
