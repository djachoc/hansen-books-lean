[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.6

**Depends on:** Assumption 19.1, Definition (19.4 local linear estimator), Definition (19.10 one-sided limits), Definition (19.10 boundary projected kernel and moments), Theorem 19.5

**Regime.** i.i.d. sample with compact support S = [x_low, x_high] and one-sided boundary regularity at lower boundary; inherited: Assumption 19.1, Theorem 19.5, Definition (19.10 boundary projected kernel and moments)

**Delivers.** O(h^2) conditional asymptotic bias and O((nh)^{-1}) conditional asymptotic variance of the local linear estimator at a boundary point

**Statement.**
**Theorem 19.6** Under the assumptions of Theorem 19.5, at a boundary point $\underline{x}$

1. $𝔼\left[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿\right]=m(\underline{x})+\frac{h^{2} m^{\prime \prime}(\underline{x}) \sigma _ {K^{\ast}}^{2}}{2}+o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right)$
2. $\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿\right]=\frac{R _ {K}^{\ast} \sigma^{2}(\underline{x})}{f(\underline{x}) n h}+o _ {p}\left(\frac{1}{n h}\right)$

**Proof.** Not proved in source. The book says: "We summarize the results without derivation (as they are more technically challenging) and instead refer interested readers to Cheng, Fan and Marron (1997) and Imbens and Kalyahnaraman (2012)."

**Note (addendum).** Mathematical completion (omitted proof of boundary LL bias and variance; Triangular-kernel optimality cited): Write $m(\underline{x}) = m(\underline{x}+)$, $m''(\underline{x}) = m''(\underline{x}+)$, $f(\underline{x}) = f(\underline{x}+) \gt 0$, and $\sigma^{2}(\underline{x}) = \sigma^{2}(\underline{x}+)$, assuming $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. on $S = [\underline{x}, \bar{x}]$ ($\underline{x} \lt \bar{x}$), $h \to 0$, $nh \to \infty$, $K$ satisfies `Definition 19.1` (with compact support $[-a, a]$, or bounded $m, f, \sigma^{2}$ on $S$), and $m \in C^{2}([\underline{x}, \underline{x} + \delta])$, $f, \sigma^{2} \in C^{0}([\underline{x}, \underline{x} + \delta])$ (existence of $f'(\underline{x}+)$ is not even required for local linear regression!). *Proof* (Ruppert and Wand (1994, Theorem 2.2); Cheng, Fan, and Marron (1997, Theorem 1)): Set $𝑨 _ {h} := \mathop{\mathrm{diag}}\nolimits(1, h)$ and $U _ {i} := (X _ {i} - \underline{x})/h \ge 0$. For $j \in \lbrace0, 1, 2, 3\rbrace$, $\widehat{\nu} _ {j} := (nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{j}K(U _ {i})$ satisfies $𝔼[\widehat{\nu} _ {j}] = \int _ {0}^{(\bar{x}-\underline{x})/h} u^{j}K(u)f(\underline{x} + hu)\thinspace du = f(\underline{x}+)\nu _ {j} + o(1)$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\nu} _ {j}] \le (nh)^{-1}\int _ {0}^{(\bar{x}-\underline{x})/h} u^{2j}K(u)^{2}f(\underline{x} + hu)\thinspace du = O((nh)^{-1}) \to 0$, so

$$
    𝑺 _ {n} := (nh)^{-1}𝑨 _ {h}^{-1}𝒁^{\prime}𝑲𝒁𝑨 _ {h}^{-1} = \begin{pmatrix} \widehat{\nu} _ {0} & \widehat{\nu} _ {1} \cr \widehat{\nu} _ {1} & \widehat{\nu} _ {2} \end{pmatrix} \xrightarrow{p} f(\underline{x}+)𝑵 _ {0}
$$

with

$$
    𝑵 _ {0} = \begin{pmatrix} \nu _ {0} & \nu _ {1} \cr \nu _ {1} & \nu _ {2} \end{pmatrix} \gt 0
$$

($\det 𝑵 _ {0} = \nu _ {0}\nu _ {2} - \nu _ {1}^{2} \gt 0$). (1) *Bias*: On $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ ($ℙ \to 1$), Taylor's expansion $m(X _ {i}) = m(\underline{x}+) + m'(\underline{x}+)h U _ {i} + \frac{1}{2}m''(\underline{x}+)h^{2}U _ {i}^{2} + r _ {i}$ (where $\sup _ {0 \le X _ {i}-\underline{x} \le ah}\vert r _ {i}\vert/(h^{2}U _ {i}^{2}) \to 0$ by right-continuity of $m''$ at $\underline{x}$) and exact finite-sample linear reproduction $(𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲𝒁(m(\underline{x}+), m'(\underline{x}+))^{\prime} = (m(\underline{x}+), m'(\underline{x}+))^{\prime}$ annihilate $m'(\underline{x}+)h U _ {i}$ identically, leaving $𝔼[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿] - m(\underline{x}+) = \frac{1}{2}h^{2}m''(\underline{x}+)e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{\nu} _ {2}, \widehat{\nu} _ {3})^{\prime} + o _ {p}(h^{2})$. By `Theorem 6.6`, $e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{\nu} _ {2}, \widehat{\nu} _ {3})^{\prime} \xrightarrow{p} e _ {1}^{\prime}𝑵 _ {0}^{-1}(\nu _ {2}, \nu _ {3})^{\prime} = \frac{\nu _ {2}^{2} - \nu _ {1}\nu _ {3}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}} = \sigma _ {K^{\ast}}^{2}$, proving Part 1 (with stochastic design remainder $O _ {p}(h^{2}/\sqrt{nh}) = o _ {p}(\sqrt{h/n}){}$). (2) *Variance*: By `Result (19.16 exact conditional variance of local polynomial estimator)`, $nh\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿] = e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1}$, where

$$
    𝑻 _ {n} := (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})^{2}\sigma^{2}(X _ {i})\begin{pmatrix} 1 & U _ {i} \cr U _ {i} & U _ {i}^{2} \end{pmatrix}
$$

satisfies

$$
    𝔼[𝑻 _ {n}] = \sigma^{2}(\underline{x}+)f(\underline{x}+)\begin{pmatrix} \pi _ {0} & \pi _ {1} \cr \pi _ {1} & \pi _ {2} \end{pmatrix} + o(1) =: \sigma^{2}(\underline{x}+)f(\underline{x}+)\boldsymbol{\Pi} _ {0} + o(1)
$$

and $\mathop{\mathrm{var}}\nolimits[(𝑻 _ {n}) _ {ab}] = O((nh)^{-1})$; hence `Theorem 6.6` gives $e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1} \xrightarrow{p} \frac{\sigma^{2}(\underline{x}+)}{f(\underline{x}+)}e _ {1}^{\prime}𝑵 _ {0}^{-1}\boldsymbol{\Pi} _ {0}𝑵 _ {0}^{-1}e _ {1} = \frac{R _ {K}^{\ast}\sigma^{2}(\underline{x}+)}{f(\underline{x}+)}$, proving Part 2 (at the upper boundary $\bar{x}$, $t = -u \ge 0$ flips the odd signs $\nu _ {1} \mapsto -\nu _ {1}$, $\nu _ {3} \mapsto -\nu _ {3}$, $\pi _ {1} \mapsto -\pi _ {1}$ in pairs, leaving both $\sigma _ {K^{\ast}}^{2}$ and $R _ {K}^{\ast}$ unchanged!). Finally, for the post-theorem claim of Cheng, Fan, and Marron (1997, Theorem 2), minimizing boundary AMSE at its optimal bandwidth minimizes the scale-invariant functional $(R _ {K}^{\ast})^{4}\vert\sigma _ {K^{\ast}}^{2}\vert^{2}$; for the Triangular kernel the boundary kernel on $[0, 1]$ is, up to the bandwidth normalization of `Definition 19.2`, $K^{\ast}(u) = 6(1 - u)(1 - 2u)$, which satisfies $\int _ {0}^{1}K^{\ast}(u)\thinspace du = 1$, $\int _ {0}^{1}uK^{\ast}(u)\thinspace du = 0$, $\int _ {0}^{1}u^{2}K^{\ast}(u)\thinspace du = -\frac{1}{10}$ and $\int _ {0}^{1}K^{\ast}(u)^{2}\thinspace du = \frac{24}{5}$, with a single sign change at $u = \frac{1}{2}$ (in general the sign change of $K^{\ast} \propto (\nu _ {2} - \nu _ {1}u)K$ is at $\nu _ {2}/\nu _ {1}$, which depends on $K$); that it uniquely minimizes this scale-invariant functional among nonnegative kernels is the content of Cheng, Fan, and Marron (1997, Theorem 2) and is not re-derived here.

**Note.** The discussion following Theorem 19.6 observes (citing Cheng, Fan, and Marron, 1997) that minimizing boundary AIMSE requires $K^\ast(u)$ to be quadratic on $[0, \infty)$, making the Triangular kernel optimal for local linear estimation at a boundary. Section 19.10 Estimation at a Boundary. Source passage: Ch_19/Ch_19.md, lines 437-440; manuscript p. 684.

**Note (references).** (1) Cheng, Ming-Yen, Jianqing Fan and J.S. Marron (1997): “On automatic boundary corrections,” *The Annals of Statistics*, 25, 1691-1708. · [DOI 10.1214/aos/1031594737](https://doi.org/10.1214/aos/1031594737) (2) Imbens, Guido W., and Karthik Kalyanaraman (2012): “Optimal bandwidth choice for the regression discontinuity estimator,” *Review of Economic Studies*, 79, 933-959. · [DOI 10.1093/restud/rdr043](https://doi.org/10.1093/restud/rdr043) (3) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BoundaryLimits.lean#L523-L614)
