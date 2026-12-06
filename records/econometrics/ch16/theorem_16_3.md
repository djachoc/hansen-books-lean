[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.3

**Depends on:** Theorem 16.1, Assumption 16.1, Theorem 16.2, Theorem 6.15

**Regime.** Unit root process $Y _ t$ satisfying Assumption 16.1 whose Wold innovations $(e _ t, ℱ _ t)$ form a martingale difference sequence with covariance matrix $\Sigma$.

**Delivers.** Functional weak convergence $Z _ n(r) = n^{-1/2} Y _ {\lfloor nr \rfloor} \xrightarrow{d} B(r)$ over $r \in [0, 1]$ to a vector Brownian motion with long-run covariance matrix $\Omega = \Theta(1)\Sigma\Theta(1)'$.

**Statement.**
**Theorem 16.3** Under Assumption 16.1 and in addition $\left(e _ {t}, ℱ _ {t}\right)$ is a MDS with covariance matrix $\Sigma$, then as a function over $r \in[0,1], Z _ {n}(r) \xrightarrow[d]{ } B(r)$ a vector Brownian motion with covariance matrix $\Omega$.

**Proof.**
Under Assumption 16.1 a unit root process can be written as $Y _ {t}=S _ {t}+U _ {t}+V _ {0}$ where $S _ {t}=\sum _ {i=1}^{t} \xi _ {t}$. Define the scaled processes $Z _ {n}(r)=n^{-1 / 2} Y _ {\lfloor n r\rfloor}$ and $S _ {n}(r)=n^{-1 / 2} S _ {\lfloor n r\rfloor}$. We find

$$
    Z _ {n}(r)=S _ {n}(r)+\frac{1}{\sqrt{n}} V _ {0}+\frac{1}{\sqrt{n}} U _ {\lfloor n r\rfloor} .
$$

If the errors $e _ {t}$ are a MDS with covariance matrix $\Sigma$ then by Theorem 16.1, $S _ {n}(r) \xrightarrow[d]{ } B(r)$, a vector Brownian motion with covariance matrix $\Omega=\Theta(1) \Sigma \Theta(1)^{\prime}$. The initial condition $n^{-1 / 2} V _ {0}$ is $o _ {p}(1)$. The third term $n^{-1 / 2} U _ {\lfloor n r\rfloor}$ is $o _ {p}(1)$ if $\sup _ {1 \leq t \leq n}\left\vert\frac{1}{\sqrt{n}} U _ {t}\right\vert=o _ {p}(1)$, which holds under Theorem 6.15 if $U _ {t}$ has a finite variance. We now show that this holds under Assumption 16.1. The latter implies that $\sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty$, as discussed before Theorem 16.2. This implies

$$
    \left\Vert\mathop{\mathrm{var}}\nolimits\left[U _ {t}\right]\right\Vert=\left\Vert\sum _ {j=0}^{\infty} \mkern0mu \Theta _ {j}^{\ast} \Sigma \Theta _ {j}^{\ast \prime}\right\Vert \leq\Vert\Sigma\Vert \sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert^{2} \leq\Vert\Sigma\Vert \max _ {j}\left\Vert\Theta _ {j}^{\ast}\right\Vert \sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty
$$

as needed.

Together we find that

$$
    Z _ {n}(r)=S _ {n}(r)+o _ {p}(1) \underset{d}{\longrightarrow} B(r) .
$$

The variance of the limiting process is $\Omega=\Theta(1) \Sigma \Theta(1)^{\prime}$. This is the "long-run variance" of $\Delta Y _ {t}$.

**Note (printed slip).** The derivation preceding the theorem prints $S _ t = \sum _ {i=1}^t \xi _ t$ with summand subscript $t$ instead of the summation index $i$; read $S _ t = \sum _ {i=1}^t \xi _ i$.

**Note (addendum).** Mathematical completion: Two hypotheses used in the proof must be stated explicitly for Lean-4 formalization: (1) $(e _ {t}, ℱ _ {t}) _ {t \in ℤ}$ is *strictly stationary and ergodic* (not merely an MDS, because `Theorem 16.1` and `Theorem 15.4` require strict stationarity and ergodicity of $(e _ {t})$ so that $\xi _ {t} = \Theta(1)e _ {t}$ is a strictly stationary, ergodic MDS and $U _ {t} = \Theta^{\ast}(\mathrm{L})e _ {t}$ is strictly stationary with identically distributed $𝔼\Vert U _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[U _ {0}]) \lt \infty$), and (2) the initial condition $Y _ {0}$ (and hence $V _ {0} = Y _ {0} - U _ {0}$) is finite almost surely ($V _ {0} = O _ {p}(1){}$). Under strict stationarity of $U _ {t}$ with $𝔼\Vert U _ {0}\Vert^{2} \lt \infty$, the family $\lbrace\Vert U _ {t}\Vert^{2}\rbrace _ {t \ge 0}$ has identical distribution and is therefore uniformly integrable, so for every ${\varepsilon \gt 0}$, $ℙ(\sup _ {0 \le r \le 1}\Vert n^{-1/2}U _ {\lfloor nr \rfloor}\Vert \gt \varepsilon)$ ${} = ℙ(\max _ {0 \le t \le n}\Vert U _ {t}\Vert \gt \varepsilon\sqrt{n})$ ${} \le \sum _ {t=0}^{n}ℙ(\Vert U _ {t}\Vert^{2} \gt \varepsilon^{2}n)$ ${} = (n + 1)ℙ(\Vert U _ {0}\Vert^{2} \gt \varepsilon^{2}n)$ ${} \le \frac{n+1}{\varepsilon^{2}n}𝔼[\Vert U _ {0}\Vert^{2}\mathbb{1}\lbrace\Vert U _ {0}\Vert^{2} \gt \varepsilon^{2}n\rbrace]$ ${} \to 0$ as $n \to \infty$ (the uniform-metric bound extending `Theorem 6.15` to $t = 0, \dots, n$). Consequently $\rho(Z _ {n}, S _ {n}) \le n^{-1/2}\Vert V _ {0}\Vert + \sup _ {0 \le r \le 1}\Vert n^{-1/2}U _ {\lfloor nr \rfloor}\Vert \xrightarrow{p} 0$, and Slutsky's lemma on $(\ell^{\infty}([0, 1]; ℝ^{m}), \rho)$ (Billingsley (1999, Theorem 3.1)) yields $Z _ {n} \xrightarrow{d} B$ with $\mathop{\mathrm{cov}}\nolimits(B(1)) = \Omega = \Theta(1)\Sigma\Theta(1)^{\prime}$.

**Note.** Derived in the text immediately preceding the theorem box using the Beveridge-Nelson decomposition, Theorem 16.1, and Theorem 6.15. Section 16.4 Functional CLT. Source passage: Ch_16/Ch_16.md, lines 202-202; proof lines 180-200; manuscript p. 554.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L12-L27). Also: [`vectorBrownianPathLaw_map_coordinates_eq`](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L29-L56), [`weakConvergesOuter_vectorBrownian_transfer`](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L58-L73), [`theorem_16_3_forall`](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L75-L90)
