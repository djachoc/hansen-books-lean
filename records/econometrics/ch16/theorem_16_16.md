[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.16

**Depends on:** Definition (16.16 non-stationary VAR representations), Definition 16.1, Definition 16.4

**Regime.** Vector $I(1)$ process satisfying $𝑫(\mathrm{L})\Delta Y _ t = e _ t$ with invertible $𝑫(z)$ and MDS innovations $e _ t$ satisfying $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼\Vert e _ t\Vert^4 \lt \infty$, and $𝔼[e _ t e _ t'] = \Sigma \gt 0$.

**Delivers.** Joint asymptotic distribution of multivariate OLS in (16.15): super-consistent $O _ p(n^{-1})$ multivariate Dickey-Fuller limit for $n\widehat{𝑨}$ and conventional $\sqrt{n}$-asymptotic normality $\mathrm{N}(0, 𝑽)$ for $\sqrt{n}(\widehat{d} - d)$.

**Statement.**
**Theorem 16.16** Assume that $\Delta Y _ {t}$ follows the VAR(p-1) process $𝑫(\mathrm{L}) \Delta Y _ {t}=e _ {t}$ with invertible $𝑫(z), 𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0, 𝔼\left\Vert e _ {t}\right\Vert^{4}\lt\infty$, and $𝔼\left[e _ {t} e _ {t}^{\prime}\right]=\Sigma\gt0$. Then as $n \rightarrow \infty$

$$
    \binom{n \widehat{𝑨}}{\sqrt{n}(\widehat{d}-d)} \xrightarrow[d]{ }\binom{\Sigma^{1 / 2} \int _ {0}^{1} d W W^{\prime}\left(\int _ {0}^{1} W W^{\prime}\right)^{-1} \Omega^{-1 / 2}}{\mathrm{\nobreakspace N}(0, 𝑽)}
$$

where $W(r)$ is vector Brownian motion and

$$
    \begin{aligned}
    𝑽 & =\left(𝑰 _ {m} \otimes 𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} \Omega\left(𝑰 _ {m} \otimes 𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} \cr
    \Omega & =𝔼\left[e _ {t} e _ {t}^{\prime} \otimes X _ {t} X _ {t}^{\prime}\right] .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {t}=𝑨 _ {1} Y _ {t-1}+𝑨 _ {2} Y _ {t-2}+\cdots+𝑨 _ {p} Y _ {t-p}+e _ {t} \qquad (16.14)
$$

$$
    \Delta Y _ {t}=𝑨 Y _ {t-1}+𝑫 _ {1} \Delta Y _ {t-1}+\cdots+𝑫 _ {p-1} \Delta Y _ {t-p+1}+e _ {t} \qquad (16.15)
$$

**Proof.** Not proved in source.

**Note (printed slip).** The symbol $\Omega$ is used with two different meanings inside the theorem: $\Omega^{-1/2}$ in the top limit block refers to the $m \times m$ long-run covariance matrix $\Omega = 𝑫(1)^{-1}\Sigma 𝑫(1)^{-1'}$ of $\Delta Y _ t$ defined before (16.14), whereas the bottom display redefines $\Omega = 𝔼[e _ t e _ t' \otimes X _ t X _ t']$ for the asymptotic covariance $𝑽$ of $\sqrt{n}(\widehat{d} - d)$.

**Note (addendum).** In the subsequent commentary on long-run impulse responses, the text writes $𝑪 = 𝑨^{-1} = (𝑰 - 𝑨 _ 1 - \dots - 𝑨 _ p)^{-1}$ and invokes the Delta Method; under the unit root hypothesis of Theorem 16.16, $𝑰 _ m - 𝑨 _ 1 - \dots - 𝑨 _ p = -𝑨 = 0$ is singular so $𝑪$ does not exist as a finite inverse (levels impulse responses do not decay to zero so cumulative impulse responses diverge linearly with the horizon).

**Note (addendum).** Mathematical completion (omitted proof and orthogonal square-root precision): Assume $(e _ {t}, ℱ _ {t})$ is strictly stationary and ergodic (in addition to $𝔼[e _ {t} \mid ℱ _ {t-1}] = 0$, $𝔼\Vert e _ {t}\Vert^{4} \lt \infty$, and ${\Sigma \gt 0}$, with finite initial values $Y _ {0}, \dots, Y _ {1-p}$), and distinguish the $m \times m$ long-run covariance $\Omega _ {Y} := 𝑫(1)^{-1}\Sigma 𝑫(1)^{-1\prime} \gt 0$ of $\Delta Y _ {t}$ from the $m^{2}(p - 1) \times m^{2}(p - 1)$ score covariance $\Omega _ {d} := 𝔼[e _ {t}e _ {t}^{\prime} \otimes X _ {t}X _ {t}^{\prime}] \lt \infty$ (finite by Cauchy–Schwarz since $𝔼\Vert e _ {t}\Vert^{4} \lt \infty$ implies $𝔼\Vert X _ {t}\Vert^{4} \lt \infty$ via Minkowski's inequality on $\Delta Y _ {t} = 𝑫(\mathrm{L})^{-1}e _ {t}$). Note $𝑸 _ {X} := 𝔼[X _ {t}X _ {t}^{\prime}] \gt 0$ because if $c^{\prime}X _ {t} = 0$ a.s. for $c \in ℝ^{m(p-1)} \setminus \lbrace0\rbrace$, write $c = (c _ {1}^{\prime}, \dots, c _ {p-1}^{\prime})^{\prime}$ and let $k$ be the smallest index with $c _ {k} \ne 0$; for the causal solution $c^{\prime}X _ {t} = c _ {k}^{\prime}e _ {t-k} + r _ {t}$ with $r _ {t}$ $ℱ _ {t-k-1}$-measurable, so MDS orthogonality gives $𝔼[(c^{\prime}X _ {t})^{2}] \ge c _ {k}^{\prime}\Sigma c _ {k} \gt 0$, contradicting $c^{\prime}X _ {t} = 0$ a.s. By partitioned OLS (`Theorem 3.5`) over $t = p + 1, \dots, n$, `Theorem 16.12` shows the cross-Gram block $n^{-3/2}\sum _ {t=p+1}^{n}Y _ {t-1}X _ {t}^{\prime} \xrightarrow{p} 0$, while `Theorem 14.9` gives $n^{-1}\sum _ {t=p+1}^{n}X _ {t}X _ {t}^{\prime} \xrightarrow{p} 𝑸 _ {X} \gt 0$ and $n^{-1/2}\sum _ {t=p+1}^{n}(e _ {t} \otimes X _ {t}) \xrightarrow{d} \mathrm{N}(0, \Omega _ {d})$ (`Theorem 14.11`), yielding $\sqrt{n}(\widehat{d} - d) \xrightarrow{d} \mathrm{N}(0, (𝑰 _ {m} \otimes 𝑸 _ {X})^{-1}\Omega _ {d}(𝑰 _ {m} \otimes 𝑸 _ {X})^{-1})$ (Sims, Stock, and Watson (1990, Theorem 1)). For $n\widehat{𝑨} = \bigl(n^{-1}\sum _ {t=p+1}^{n}e _ {t}Y _ {t-1}^{\prime}\bigr)\bigl(n^{-2}\sum _ {t=p+1}^{n}Y _ {t-1}Y _ {t-1}^{\prime}\bigr)^{-1} + o _ {p}(1)$, let $W(r)$ be the $m$-dimensional standard Brownian motion defined by $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}e _ {t} \xrightarrow{d} \Sigma^{1/2}W(r)$ (`Theorem 16.1`). By the Beveridge–Nelson decomposition (`Theorem 16.2` and `Theorem 16.3`), *jointly* with this innovation partial sum we have $n^{-1/2}Y _ {\lfloor nr \rfloor} = 𝑫(1)^{-1}n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}e _ {t} + o _ {p}(1) \xrightarrow{d} 𝑫(1)^{-1}\Sigma^{1/2}W(r)$. Applying `Theorem 16.6` and the CMT yields $n\widehat{𝑨} \xrightarrow{d} \bigl[\Sigma^{1/2}\bigl(\int _ {0}^{1}dW\thinspace W^{\prime}\bigr)\Sigma^{1/2}𝑫(1)^{-1\prime}\bigr]\bigl[𝑫(1)^{-1}\Sigma^{1/2}\bigl(\int _ {0}^{1}WW^{\prime}\bigr)\Sigma^{1/2}𝑫(1)^{-1\prime}\bigr]^{-1} = \Sigma^{1/2}\bigl(\int _ {0}^{1}dW\thinspace W^{\prime}\bigr)\bigl(\int _ {0}^{1}WW^{\prime}\bigr)^{-1}\Sigma^{-1/2}𝑫(1)$ (Lütkepohl (2005, Section 7.2.2, Result 9)). **Crucial Lean-4 matrix square-root note**: Notice $(\Sigma^{-1/2}𝑫(1))^{\prime}(\Sigma^{-1/2}𝑫(1)) = 𝑫(1)^{\prime}\Sigma^{-1}𝑫(1) = \Omega _ {Y}^{-1}$, so $\Sigma^{-1/2}𝑫(1) = 𝑼\Omega _ {Y}^{-1/2}$ for the orthogonal matrix $𝑼 := \Sigma^{-1/2}𝑫(1)\Omega _ {Y}^{1/2} \in O(m)$! Thus the printed formula $\Sigma^{1/2}(\int _ {0}^{1}dW\thinspace W^{\prime})(\int _ {0}^{1}WW^{\prime})^{-1}\Omega _ {Y}^{-1/2}$ holds literally when $\Omega _ {Y}^{-1/2}$ denotes the asymmetric factor $\Sigma^{-1/2}𝑫(1)$ (or when $m = 1$ with $\det 𝑫(1) \gt 0$, or $p = 1$ so $𝑫(1) = 𝑰 _ {m}$ and $𝑼 = 𝑰 _ {m}$), whereas if $\Omega _ {Y}^{-1/2}$ denotes the *symmetric* positive-definite square root (`Theorem A.4`), the exact limit is $\Sigma^{1/2}(\int _ {0}^{1}dW\thinspace\widetilde{W}^{\prime})(\int _ {0}^{1}\widetilde{W}\widetilde{W}^{\prime})^{-1}\Omega _ {Y}^{-1/2}$ with rotated standard Brownian motion $\widetilde{W}(r) := 𝑼^{\prime}W(r)$. **Solution selection.** The vector $I(1)$ regime uses the stationary causal VAR solution for $\Delta Y _ t$. The displayed recurrence and root condition alone allow a two-sided homogeneous term. In the scalar case $D(z)=1-z/2$, the transient $c\thinspace2^{-t}$ from Theorem 16.13 changes the date-zero lag moment to $4/3+4c^2$ and leaves the forward sample limit at ${4}/3$. Use the stationary-causal convention, together with the innovation assumptions above, when identifying the short-run covariance.

**Note.** In the top limit block $W(r)$ denotes $m$-dimensional standard Brownian motion (matching the explicit scale factors $\Sigma^{1/2}$ and $\Omega^{-1/2}$). Section 16.16 NonStationary VARs. Source passage: Ch_16/Ch_16.md, lines 949-962; manuscript p. 577.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (2) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch16/VARAsymptotics.lean#L238-L445). Added: the differenced series is the stationary solution of its recursion. The recursion alone also has solutions with a decaying transient term.
