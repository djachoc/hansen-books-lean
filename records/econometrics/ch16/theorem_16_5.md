[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.5

**Depends on:** Theorem 16.3, Theorem 16.4, Result (16.6 sample mean and linear trend regression under a unit root), Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)

**Regime.** Unit root process $Y _ t$ satisfying the conditions of either Theorem 16.3 or Theorem 16.4 as $n \to \infty$.

**Delivers.** Functional weak convergence of the demeaned process $Z _ n^\ast(r) \xrightarrow{d} B^\ast(r)$, OLS linearly detrended process $Z _ n^{\ast\ast}(r) \xrightarrow{d} B^{\ast\ast}(r)$, and first-difference detrended process $\widetilde{Z} _ n(r) \xrightarrow{d} V(r)$.

**Statement.**
**Theorem 16.5** Under the conditions of either Theorem 16.3 or Theorem 16.4, then as $n \rightarrow \infty$

1. $Z _ {n}^{\ast}(r) \xrightarrow[d]{ } B^{\ast}(r)$
2. $Z _ {n}^{\ast \ast}(r) \xrightarrow[d]{ } B^{\ast \ast}(r)$
3. $\widetilde{Z} _ {n}(r) \xrightarrow[d]{ } V(r)$.

**Proof.** Not proved separately in source; the three weak limits are established inline in Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge) via the continuous mapping theorem from Theorem 16.3, Theorem 16.4, and Result (16.6 sample mean and linear trend regression under a unit root).

**Note (addendum).** Mathematical completion (omitted proof via uniform-metric CMT): Under `Theorem 16.3` or `Theorem 16.4`, replacing $Y _ {t}$ by $Y _ {t} - Y _ {0}$ leaves $Y _ {t}^{\ast}$, $Y _ {t}^{\ast\ast}$, and $\widetilde{Y} _ {t}$ algebraically unchanged, so we may assume $Y _ {0} = 0$, giving $Z _ {n} \xrightarrow{d} B$ in $(\ell^{\infty}([0, 1]; ℝ^{m}), \rho)$ with $𝑴 _ {1} = \int _ {0}^{1}X(s)X(s)^{\prime}\thinspace ds = \bigl[\substack{1\cr 1/2}\mkern4mu \substack{1/2\cr 1/3}\bigr] \gt 0$ ($X(s) = (1, s)^{\prime}$). Define the three linear operators $T _ {1}, T _ {2}, T _ {3} : \ell^{\infty}([0, 1]; ℝ^{m}) \to \ell^{\infty}([0, 1]; ℝ^{m})$ by $(T _ {1}\nu)(r) := \nu(r) - \int _ {0}^{1}\nu(s)\thinspace ds$, $(T _ {2}\nu)(r) := \nu(r) - (\int _ {0}^{1}\nu(s)X(s)^{\prime}\thinspace ds)𝑴 _ {1}^{-1}X(r)$, and $(T _ {3}\nu)(r) := \nu(r) - r\nu(1)$. Each $T _ {j}$ is bounded and linear—hence globally Lipschitz and continuous—under the uniform metric $\rho$: $\rho(T _ {1}\nu _ {1}, T _ {1}\nu _ {2}) \le 2\rho(\nu _ {1}, \nu _ {2})$, $\rho(T _ {3}\nu _ {1}, T _ {3}\nu _ {2}) \le 2\rho(\nu _ {1}, \nu _ {2})$, and $\rho(T _ {2}\nu _ {1}, T _ {2}\nu _ {2}) \le (1 + \sup _ {0 \le r \le 1}\Vert X(r)\Vert\thinspace\Vert 𝑴 _ {1}^{-1}\Vert\int _ {0}^{1}\Vert X(s)\Vert\thinspace ds)\rho(\nu _ {1}, \nu _ {2})$. By the functional Continuous Mapping Theorem (van der Vaart and Wellner (2023, Theorem 1.3.6)), $T _ {1}Z _ {n} \xrightarrow{d} T _ {1}B = B^{\ast}$, $T _ {2}Z _ {n} \xrightarrow{d} T _ {2}B = B^{\ast\ast}$, and $T _ {3}Z _ {n} \xrightarrow{d} T _ {3}B = V$. Finally, the finite-sample discretization remainders vanish uniformly on $[0, 1]$: (1) $\rho(Z _ {n}^{\ast}, T _ {1}Z _ {n}) = \vert n^{-3/2}(Y _ {n} - Y _ {0})\vert = n^{-1}\Vert Z _ {n}(1)\Vert = O _ {p}(n^{-1}) \xrightarrow{p} 0$; (2) since $𝑴 _ {1n} := D _ {n}^{-1}n^{-1}\sum _ {t=1}^{n}X _ {t}X _ {t}^{\prime}D _ {n}^{-1} = 𝑴 _ {1} + O(n^{-1})$ is invertible for all $n \ge 2$ and $\sup _ {0 \le r \le 1}\Vert X(\lfloor nr \rfloor / n) - X(r)\Vert \le n^{-1}$, $\rho(Z _ {n}^{\ast\ast}, T _ {2}Z _ {n}) = O _ {p}(n^{-1}) \xrightarrow{p} 0$; and (3) $\rho(\widetilde{Z} _ {n}, T _ {3}Z _ {n}) = \sup _ {0 \le r \le 1}\vert r - \lfloor nr \rfloor / n\vert\thinspace\Vert Z _ {n}(1)\Vert \le n^{-1}\Vert Z _ {n}(1)\Vert = O _ {p}(n^{-1}) \xrightarrow{p} 0$. Functional Slutsky yields Parts 1–3.

**Note.** Section 16.7 Demeaning and Detrending. Source passage: Ch_16/Ch_16.md, lines 371-375; manuscript p. 558.

**Note (references).** (1) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/UnitRootLinearTrend.lean#L557-L594). Also: [`theorem_16_5_of_theorem_16_3`](../../../lean/Hansen_METRICS/Ch16/UnitRootSampleMeanAndTrend.lean#L38-L65)
