[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 6 of 8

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

---

### Definition 16.5

**Depends on:** Definition 16.2, Definition 16.3

**Statement.**
**Definition 16.5** The $m \times 1$ non-deterministic series $Y _ {t}$ is **cointegrated** if there exists a full rank $m \times m$ matrix $\left[\beta, \beta _ {\perp}\right]$ such that $\beta^{\prime} Y _ {t} \in ℝ^{r}$ and $\beta _ {\perp}^{\prime} \Delta Y _ {t} \in ℝ^{m-r}$ are $I(0)$. The $r$ vectors in $\beta$ are called the **cointegrating vectors**. The variable $Z _ {t}=\beta^{\prime} Y _ {t}$ is called the **equilibrium error**.

**Note (addendum).** Mathematical completion: Here $0 \lt r \lt m$ (at $r = 0$, $\beta$ is empty and $Y _ {t}$ is non-cointegrated full-rank $I(1)$; at $r = m$, $\beta _ {\perp}$ is empty and $Y _ {t}$ itself is full-rank $I(0){}$), $\beta \in ℝ^{m \times r}$ and $\beta _ {\perp} \in ℝ^{m \times (m - r)}$ each have full column rank, and for vector processes "are $I(0)$" means *full-rank* $I(0)$ in the sense of `Definition 16.3` (jointly weakly stationary with strictly positive-definite $r \times r$ and $(m - r) \times (m - r)$ long-run covariance matrices, as explicitly used in Part 1 of the proof of `Theorem 16.17`: $\beta _ {\perp}^{\prime}\Theta(1)\Sigma\Theta(1)^{\prime}\beta _ {\perp} \gt 0$, and typically $\beta^{\prime}\beta _ {\perp} = 0$ is chosen without loss of generality so $[\beta, \beta _ {\perp}]$ is nonsingular). Notice that `Definition 16.5` allows individual coordinates $Y _ {j t}$ to be $I(0)$ (corresponding to a unit-vector column in $\beta$, as in Lütkepohl (2005, Section 6.1)), whereas Engle and Granger (1987) additionally require every single coordinate $Y _ {j t}$ to be $I(1)$. Identification is Grassmannian: for any $𝑭 \in \mathrm{GL} _ {r}(ℝ)$, $\widetilde{\beta} = \beta 𝑭$ spans the same $r$-dimensional cointegrating subspace $\mathop{\mathrm{col}}\nolimits(\beta) \in \mathrm{Gr}(r, m)$; the triangular normalization $\beta = (𝑰 _ {r}, -𝑩^{\prime})^{\prime}$ uniquely identifies $𝑩 \in ℝ^{(m-r) \times r}$ *if and only if* the top $r \times r$ block $\beta _ {1}$ of $\beta$ is nonsingular (reorder the $m$ variables if $\det(\beta _ {1}) = 0$).

**Note.** Defines cointegration of an $m \times 1$ non-deterministic series $Y _ t$, the $m \times r$ matrix $\beta$ of cointegrating vectors, and the $r \times 1$ stationary equilibrium error $Z _ t = \beta' Y _ t$. The commentary notes that only the cointegrating space $\mathop{\mathrm{span}}\nolimits(\beta)$ is identified, so $\beta$ requires normalization (such as setting one entry to ${1}$ when $r=1$, $\beta = (𝑰 _ r, \beta^{\ast'})'$, or $\beta'\beta = 𝑰 _ r$). Section 16.17 Cointegration. Source passage: Ch_16/Ch_16.md, lines 984-984; manuscript p. 579.

**Note (references).** (1) Engle, Robert F. and Clive W. J. Granger (1987): “Co-integration and error correction: Representation, estimation and testing,” *Econometrica*, 55, 251-276. · [DOI 10.2307/1913236](https://doi.org/10.2307/1913236) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Theorem 16.17

**Depends on:** Assumption 16.1, Theorem 16.2, Definition 16.5, Theorem 15.2, Theorem 15.3

**Regime.** Cointegrated non-deterministic $m \times 1$ process $Y _ t$ with $m \times r$ cointegrating matrix $\beta$ satisfying the 1-summability condition (16.1) (plus invertibility/rank conditions in Parts 3-5).

**Delivers.** Granger Representation Theorem: reduced-rank Wold sum $\Theta(1) = \beta _ \perp \eta'$ and drift $\theta = \beta _ \perp \gamma$, common-trend Beveridge-Nelson representation (16.17), convergent $\mathop{\mathrm{VAR}}\nolimits(\infty)$ (16.18), and vector error-correction representations (16.19) and (16.20).

**Statement.**
**Theorem 16.17 Granger Representation Theorem.** If non-deterministic $Y _ {t} \in$ $ℝ^{m}$ is cointegrated with $m \times r$ cointegrating vectors $\beta$ and (16.1) holds, then

1. The coefficients of the Wold representation

$$
    \Delta Y _ {t}=\theta+\Theta(\mathrm{L}) e _ {t} \qquad (16.16)
$$

satisfy $\Theta(1)=\beta _ {\perp} \eta^{\prime}$ and $\theta=\beta _ {\perp} \gamma$ for some full-rank $m \times(m-r)$ matrix $\eta$ and some $(m-r) \times 1 \gamma$.

2. The Beveridge-Nelson decomposition of $Y _ {t}$ is

$$
    Y _ {t}=\beta _ {\perp}\left(\gamma t+\eta^{\prime} S _ {t}\right)+U _ {t}+V _ {0} \qquad (16.17)
$$

where $S _ {t}=\sum _ {i=1}^{t} e _ {t}, U _ {t}=\Theta^{\ast}(\mathrm{\nobreakspace L}) e _ {t}$ is a stationary linear process, and $V _ {0}=$ $Y _ {0}-U _ {0}$ is an initial condition.

3. Suppose that (a) all complex solutions to $\mathop{\mathrm{det}}\nolimits(\Theta(z))=0$ are either $z=1$ or $\vert z\vert \geq 1+\delta$ for some ${\delta\gt0}$; (b) $\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}$ is full rank, where $\eta _ {\perp}$ is a full rank $m \times r$ matrix such that $\eta^{\prime} \eta _ {\perp}=0$. Then $Y _ {t}$ has the (infinite-order) convergent VAR representation

$$
    𝑨(\mathrm{L}) Y _ {t}=a+e _ {t} \qquad (16.18)
$$

where the coefficients satisfy $𝑨(1)=-\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime}$. All complex solutions to $\mathop{\mathrm{det}}\nolimits(𝑨(z))=0$ are either $z=1$ or $\vert z\vert \geq 1+\delta$ for some ${\delta\gt0}$.

4. Under the assumptions of part 3 plus $\sum _ {j=0}^{\infty}\left\Vert\sum _ {k=0}^{\infty} k \Theta _ {j+k}\right\Vert^{2}\lt\infty$ the VAR representation can be written in error-correction form

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t} \qquad (16.19)
$$

where $\Gamma(\mathrm{L})$ is a lag polynomial with absolutely summable coefficient matrices and $\alpha=-\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1}$.

5. If $\theta=0$ in the Wold representation (16.16) then $\gamma=0$ in (16.17) so there is no linear trend in (16.17). The intercept in (16.18) and (16.19) equals $a=\alpha \mu$ where $\mu$ is $r \times 1$. Equation (16.19) can be written as

$$
    \Delta Y _ {t}=\alpha\left(\beta^{\prime} Y _ {t-1}+\mu\right)+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+e _ {t} . \qquad (16.20)
$$

**Referenced equations:**

$$
    \sum _ {j=0}^{\infty}\left\Vert\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell}\right\Vert\lt\infty . \qquad (16.1)
$$

**Proof.**


**Part 1**: The definition of cointegration implies that $\Delta Y _ {t}$ is stationary with a finite covariance matrix. By the multivariate Wold representation (Theorem 15.2), $\Delta Y _ {t}=\theta+\Theta(\mathrm{L}) e _ {t}$ with the errors white noise. Premultiplication by $\beta^{\prime}$ yields $\beta^{\prime} \Delta Y _ {t}=\beta^{\prime} \theta+\beta^{\prime} \Theta(\mathrm{L}) e _ {t}$ which has long-run variance $\beta^{\prime} \Theta(1) \Sigma \Theta(1)^{\prime} \beta$ where $\Sigma$ is the covariance matrix of $e _ {t}$. The assumption that $\beta^{\prime} Y _ {t}$ is $I(0)$ implies that $\beta^{\prime} \theta=0$ (else $\beta^{\prime} Y _ {t}$ will have a time trend). This implies $\theta$ lies in the range space of $\beta _ {\perp}$, hence $\theta=\beta _ {\perp} \gamma$ for some $\gamma$. Also, the assumption that $\beta^{\prime} Y _ {t}$ is $I(0)$ implies that $\beta^{\prime} \Delta Y _ {t}$ is $I(-1)$, which implies that its long-run covariance matrix equals zero. This implies that $\beta^{\prime} \Theta(1)=0$ and hence $\Theta(1)=\beta _ {\perp} \eta^{\prime}$ for some matrix $\eta$. The assumption that $\beta _ {\perp}^{\prime} \Delta Y _ {t}$ is $I(0)$ implies that $\beta _ {\perp}^{\prime} \Theta(1) \Sigma \Theta(1)^{\prime} \beta _ {\perp}\gt0$ which implies that $\Theta(1)$ must have rank $m-r$ and hence so does the matrix $\eta$.

**Part 2**: The Beveridge-Nelson decomposition plus $\Theta(1)=\beta _ {\perp} \eta^{\prime}$ implies $\Theta(\mathrm{L})=\beta _ {\perp} \eta^{\prime}+\Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})$. Applied to the Wold representation we obtain $\Delta Y _ {t}=\beta _ {\perp} \gamma+\beta _ {\perp} \eta^{\prime} e _ {t}+\Theta^{\ast}(\mathrm{\nobreakspace L}) \Delta e _ {t}$. Summing we find the stated representation.

**Part 3**: Without loss of generality assume that $H=\left[\beta, \beta _ {\perp}\right]$ is orthonormal. Also define the orthonormal matrix $H _ {\eta}=\left[\eta _ {\perp}, \bar{\eta}\right]$ where $\bar{\eta}=\eta\left(\eta^{\prime} \eta\right)^{-1 / 2}$. Define $X _ {t}=H^{\prime} Y _ {t}$. The Wold representation implies $\Delta X _ {t}=$ $\binom{0}{\gamma}+𝑪(\mathrm{L}) e _ {t}$ where using the Beveridge-Nelson decomposition

$$
    𝑪(\mathrm{L})=H^{\prime}\left(\beta _ {\perp} \eta^{\prime}+\Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})\right)=\binom{\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})}{\eta^{\prime}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})} .
$$

Partition $X _ {t}=\left(X _ {1 t}, X _ {2 t}\right)$ comformably with $H$. We see that

$$
    \binom{\Delta X _ {1 t}}{\Delta X _ {2 t}}=\binom{\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L}) e _ {t}}{\gamma+\eta^{\prime} e _ {t}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L}) e _ {t}} .
$$

Summing the first equation we obtain

$$
    \binom{X _ {1 t}}{\Delta X _ {2 t}}=\binom{\mu}{\gamma}+𝑫(\mathrm{L}) H _ {\eta}^{\prime} e _ {t} \qquad (16.28)
$$

where $\mu=X _ {1,0}-\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) e _ {0}$ and

$$
    𝑫(\mathrm{L})=\binom{\beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})}{\eta^{\prime}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L})(1-\mathrm{L})} H _ {\eta}=\left(\begin{array}{cc}
    \beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \eta _ {\perp} & \beta^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \bar{\eta} \cr
    \beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \eta _ {\perp}(1-\mathrm{L}) & \left(\eta^{\prime} \eta\right)^{1 / 2}+\beta _ {\perp}^{\prime} \Theta^{\ast}(\mathrm{\nobreakspace L}) \bar{\eta}(1-\mathrm{L})
    \end{array}\right) .
$$

This is an invertible matrix polynomial. To see this, first observe that

$$
    𝑫(1)=\left(\begin{array}{cc}
    \beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp} & \beta^{\prime} \Theta^{\ast}(1) \bar{\eta} \cr
    0 & \left(\eta^{\prime} \eta\right)^{1 / 2}
    \end{array}\right)
$$

which is full rank under the assumption that $\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}$ is full rank. This means that $\mathop{\mathrm{det}}\nolimits(𝑫(z))$ has no unit roots. Second, (16.28) and the definition of $X _ {t}$ imply that

$$
    𝑫(z)=\left(\begin{array}{cc}
    1-z & 0 \cr
    0 & 1
    \end{array}\right) H \Theta(z) H _ {\eta} .
$$

Since $H$ and $H _ {\eta}$ are full rank this implies that the solutions to $\mathop{\mathrm{det}}\nolimits(𝑫(z))=0$ are solutions to $\mathop{\mathrm{det}}\nolimits(\Theta(z))=0$ and hence satisfy $\vert z\vert \geq 1+\delta$ (because $z \neq 1$ ) by the assumption on $\Theta(z)$. Together we have shown that $𝑫(\mathrm{L})$ is invertible. Thus (16.28) implies

$$
    H _ {\eta} 𝑫(\mathrm{L})^{-1}\binom{X _ {1 t}}{\Delta X _ {2 t}}=a+e _ {t} \qquad (16.29)
$$

where

$$
    a=H _ {\eta} 𝑫(1)^{-1}\binom{\mu}{\gamma} .
$$

(16.29) is a VAR representation for ( $\beta^{\prime} Y _ {t}, \beta _ {\perp}^{\prime} \Delta Y _ {t}$ ) with all roots satisfying $\vert z\vert \geq 1+\delta$. This implies a VAR representation for $Y _ {t}$ which is equation (16.18) with

$$
    𝑨(z)=H _ {\eta} 𝑫(z)^{-1}\binom{\beta^{\prime}}{\beta _ {\perp}^{\prime}(1-z)} .
$$

By partitioned matrix inversion we calculate

$$
    \begin{aligned}
    𝑨(1) & =H _ {\eta} 𝑫(1)^{-1}\binom{\beta^{\prime}}{0} \cr
    & =\left[\eta _ {\perp}, \bar{\eta}\right]\left(\begin{array}{cc}
    \left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} & -\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime} \Theta^{\ast}(1) \eta \cr
    0 & \left(\eta^{\prime} \eta\right)^{-1 / 2}
    \end{array}\right)\binom{\beta^{\prime}}{0} \cr
    & =\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime} \cr
    & =-\alpha \beta^{\prime} .
    \end{aligned}
$$

as claimed.

**Part 4**. Under the assumption $\sum _ {j=0}^{\infty}\left\Vert\sum _ {k=0}^{\infty} k \Theta _ {j+k}\right\Vert^{2}\lt\infty$, Theorem 15.3 implies that the coefficients $𝑨 _ {k}^{\ast}=$ $\sum _ {j=0}^{\infty} 𝑨 _ {j+k}$ are absolutely summable. We can then apply the Beveridge-Nelson decomposition $𝑨(z)=$ $𝑨(1)+𝑨^{\ast}(z)(1-z)$. Applying $𝑨(1)=-\alpha \beta^{\prime}$ and a little rewriting yields

$$
    𝑨(z)=𝑰 _ {m}(1-z)-\alpha \beta^{\prime} z-\left(𝑰 _ {m}+\alpha \beta^{\prime}-𝑨^{\ast}(z)\right)(1-z) .
$$

Applied to (16.18) we obtain the stated result with $\Gamma(\mathrm{L})=𝑰 _ {m}+\alpha \beta^{\prime}-𝑨^{\ast}(z)$. The coefficients of $\Gamma(\mathrm{L})$ are absolutely summable because the coefficients $𝑨 _ {k}^{\ast}$ are.

**Part 5**. The assumption $\theta=0$ direct implies $\gamma=0$. This implies

$$
    \begin{aligned}
    a & =H _ {\eta} 𝑫(1)^{-1}\binom{\mu}{0} \cr
    & =\left[\eta _ {\perp}, \bar{\eta}\right]\left(\begin{array}{cc}
    \left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} & -\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \beta^{\prime} \Theta^{\ast}(1) \eta \cr
    0 & \left(\eta^{\prime} \eta\right)^{-1 / 2}
    \end{array}\right)\binom{\mu}{0} \cr
    & =\eta _ {\perp}\left(\beta^{\prime} \Theta^{\ast}(1) \eta _ {\perp}\right)^{-1} \mu \cr
    & =\alpha \mu
    \end{aligned}
$$

as claimed.

**Note (printed slip).** Part 2 prints $S _ t = \sum _ {i=1}^t e _ t$ with summand subscript $t$ instead of the summation index $i$; read $S _ t = \sum _ {i=1}^t e _ i$.

**Note (printed slip).** Part 3 prints $𝑨(1) = -\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1} \beta'$ with a leading minus sign, whereas partitioned inversion of $𝑫(1)$ in Part 3 of the proof yields $𝑨(1) = +\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1} \beta' = -\alpha \beta'$ (matching $\alpha = -\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1}$ in Part 4 and $𝑨(1) = -\alpha\beta'$ in $\Delta Y _ t = \alpha\beta' Y _ {t-1} + \Gamma(\mathrm{L})\Delta Y _ {t-1} + a + e _ t$); in Part 4 of the proof $\Gamma(\mathrm{L}) = 𝑰 _ m + \alpha\beta' - 𝑨^\ast(z)$ mixes $\mathrm{L}$ and $z$ and omits the lag shift $z$, and in Part 5 of the proof $\eta _ \perp (\beta' \Theta^\ast(1) \eta _ \perp)^{-1} \mu$ equals $-\alpha\mu$ rather than $+\alpha\mu$ (absorbing the sign into $\mu$).

**Note (printed slip).** The commentary on Part 2 states that cointegrated $Y _ t$ possesses $r$ 'unit roots and linear trends' and $m - r$ 'stationary processes'; since $\beta$ is $m \times r$ and $\beta _ \perp$ is $m \times (m - r)$, the counts are reversed: $Y _ t$ has $m - r$ common unit-root/trend components and $r$ stationary cointegrating relations.

**Note (addendum).** Mathematical completion: Making all five parts of the Granger Representation Theorem (Engle and Granger (1987), Johansen (1991, Theorem 4.1), Johansen (1995, Theorem 4.5)) completely rigorous in Lean 4 requires five algebraic/analytic verifications: (1) *Part 1 (*$\Delta Y _ {t}$ *stationarity and Wold preconditions)*: Because $H := [\beta, \beta _ {\perp}] \in \mathrm{GL} _ {m}(ℝ)$ is nonsingular and both $Z _ {t} := \beta^{\prime}Y _ {t}$ (hence $\Delta Z _ {t} = (1 - \mathrm{L})Z _ {t}$) and $U _ {2t} := \beta _ {\perp}^{\prime}\Delta Y _ {t}$ are weakly stationary, $\Delta Y _ {t} = (H^{\prime})^{-1}(\Delta Z _ {t}^{\prime}, U _ {2t}^{\prime})^{\prime}$ is weakly stationary with finite covariance; assuming $\Delta Y _ {t}$ is purely non-deterministic up to its constant mean $\theta = 𝔼[\Delta Y _ {t}]$ with *nonsingular* Wold innovation covariance $\Sigma = \mathop{\mathrm{var}}\nolimits[e _ {t}] \gt 0$ (`Theorem 15.2`), zero long-run covariance $\beta^{\prime}\Theta(1)\Sigma\Theta(1)^{\prime}\beta = 0$ implies $\Sigma^{1/2}\Theta(1)^{\prime}\beta = 0 \implies \beta^{\prime}\Theta(1) = 0$ (note ${\Sigma \gt 0}$ is essential here: if $\Sigma$ were singular, $\beta^{\prime}\Theta(1)$ could be nonzero on $\ker(\Sigma)$!), hence $\mathop{\mathrm{col}}\nolimits(\Theta(1)) \subset \ker(\beta^{\prime}) = \mathop{\mathrm{col}}\nolimits(\beta _ {\perp})$, i.e. $\Theta(1) = \beta _ {\perp}\eta^{\prime}$, and full-rank $I(0)$ of $\beta _ {\perp}^{\prime}\Delta Y _ {t}$ (`Definition 16.3`, $\beta _ {\perp}^{\prime}\Theta(1)\Sigma\Theta(1)^{\prime}\beta _ {\perp} = (\beta _ {\perp}^{\prime}\beta _ {\perp})\eta^{\prime}\Sigma\eta(\beta _ {\perp}^{\prime}\beta _ {\perp}) \gt 0$) forces $\mathop{\mathrm{rank}}\nolimits(\eta) = m - r$. (2) *Part 3 (transpose in* $𝑫(z)$ *factorization and Wiener–Lévy invertibility)*: In (16.28), $\mu = X _ {1,0} - \beta^{\prime}\Theta^{\ast}(\mathrm{L})e _ {0}$ must be an a.s. constant (not necessarily ${0}$) by stationarity, so that $X _ {1t} = \mu + \beta^{\prime}\Theta^{\ast}(\mathrm{L})e _ {t}$ has $\mu = 𝔼[\beta^{\prime}Y _ {t}]$; in the display relating $𝑫(z)$ to $\Theta(z)$, correct two printed slips: $H^{\prime}$ (not $H$) premultiplies $\Theta(z)$, and $(1 - z)^{-1}𝑰 _ {r}$ (not $(1 - z)𝑰 _ {r}$) scales the top $r$ rows, i.e. $\mathop{\mathrm{diag}}\nolimits((1 - z)𝑰 _ {r}, 𝑰 _ {m-r})𝑫(z) = H^{\prime}\Theta(z)H _ {\eta}$! Thus for every $z \in ℂ \setminus \lbrace1\rbrace$, $\det 𝑫(z) = 0 \iff \det\Theta(z) = 0 \implies \vert z\vert \ge 1 + \delta$, while at $z = 1$, $\det 𝑫(1) = \det(\beta^{\prime}\Theta^{\ast}(1)\eta _ {\perp})\det((\eta^{\prime}\eta)^{1/2}) \ne 0$ by assumption 3(b) (which rules out $I(2)$ roots at $z = 1$!). Since $\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert \lt \infty$ by (16.1), the entries of $𝑫(z)$ have absolutely summable power series and $\det 𝑫(z) \ne 0$ on $\lbrace\vert z\vert \le 1\rbrace$, so the matrix Wiener–Lévy theorem (or analyticity on $\lbrace\vert z\vert \lt 1 + \delta\rbrace$ when $\Theta(z)$ itself is analytic on $\lbrace\vert z\vert \lt 1 + \delta\rbrace$, cf. `Theorem 15.3`) gives $𝑫(z)^{-1} = \sum _ {j=0}^{\infty}𝑭 _ {j}z^{j}$ with $\sum _ {j=0}^{\infty}\Vert 𝑭 _ {j}\Vert \lt \infty$, hence $𝑨(z) = H _ {\eta}𝑫(z)^{-1}\bigl(\substack{\beta^{\prime}\cr \beta _ {\perp}^{\prime}(1 - z)}\bigr)$ has absolutely summable coefficients with $𝑨(0) = H _ {\eta}𝑫(0)^{-1}H^{\prime} = \Theta(0)^{-1} = 𝑰 _ {m}$, $𝑨(1) = +\eta _ {\perp}(\beta^{\prime}\Theta^{\ast}(1)\eta _ {\perp})^{-1}\beta^{\prime} = -\alpha\beta^{\prime}$ (fixing the extra minus sign in Part 3's statement; also in the partitioned $𝑫(1)^{-1}$ display of the Part 3 proof the $(1, 2)$ block of $𝑫(1)^{-1}$ ends with $\bar{\eta}(\eta^{\prime}\eta)^{-1/2}$ rather than $\eta$), and $\det 𝑨(z) = \pm(1 - z)^{m-r}/\det 𝑫(z)$ has exact root multiplicity $m - r$ at $z = 1$ and all other roots in $\lbrace\vert z\vert \ge 1 + \delta\rbrace$. (3) *Part 4 (exact lag-shifted VECM identity)*: Writing $𝑨(z) = 𝑰 _ {m} - \sum _ {j=1}^{\infty}𝑨 _ {j}^{\mathrm{lev}}z^{j}$ (note $𝑨(z)$ has constant term $𝑰 _ {m}$ and $𝑨(1) = -\alpha\beta^{\prime}$), the exact polynomial identity matching (16.19) $\Delta Y _ {t} = \alpha\beta^{\prime}Y _ {t-1} + \Gamma(\mathrm{L})\Delta Y _ {t-1} + a + e _ {t}$ is $𝑨(z) = 𝑰 _ {m}(1 - z) - \alpha\beta^{\prime}z - \Gamma(z)z(1 - z)$, where $\Gamma(z) = \sum _ {k=0}^{\infty}\Gamma _ {k}z^{k}$ has coefficients $\Gamma _ {k} = -\sum _ {j=k+2}^{\infty}𝑨 _ {j}^{\mathrm{lev}} = \sum _ {j=k+2}^{\infty}𝑨 _ {j}$ ($𝑨 _ {j}$ the $z^{j}$-coefficient of $𝑨(z)$ for $j \ge 1$). Under 1-summability $\sum _ {j=1}^{\infty}j\Vert\Theta _ {j}\Vert \lt \infty$ plus 2-summability $\sum _ {j=1}^{\infty}j^{2}\Vert\Theta _ {j}\Vert \lt \infty$ (stronger/cleaner than the printed $L^{2}$ tail condition, or via `Theorem 15.3` when $\Theta(z)$ is analytic on $\lbrace\vert z\vert \lt 1 + \delta\rbrace$ so $\Vert 𝑨 _ {j}\Vert$ decays exponentially!), $\sum _ {k=0}^{\infty}\Vert\Gamma _ {k}\Vert \le \sum _ {j=2}^{\infty}(j - 1)\Vert 𝑨 _ {j}\Vert \lt \infty$. (4) *Part 5*: When $\theta = 0$, $\beta _ {\perp}\gamma = 0 \implies \gamma = 0$ (since $\beta _ {\perp}$ has full column rank), and $a = H _ {\eta}𝑫(1)^{-1}(\mu^{\prime}, 0)^{\prime} = \eta _ {\perp}(\beta^{\prime}\Theta^{\ast}(1)\eta _ {\perp})^{-1}\mu = -\alpha\mu$ (so (16.20) holds with $\widetilde{\mu} := -\mu = -𝔼[\beta^{\prime}Y _ {t}]$, making $𝔼[\beta^{\prime}Y _ {t-1} + \widetilde{\mu}] = 0$).

**Note.** The commentary on Part 4 names equation (16.19) the error-correction representation and $\alpha\beta' Y _ {t-1}$ the error-correction term. Section 16.17 Cointegration. Source passage: Ch_16/Ch_16.md, lines 990-1015; proof lines 1517-1624; manuscript p. 580.

**Note (references).** (1) Engle, Robert F. and Clive W. J. Granger (1987): “Co-integration and error correction: Representation, estimation and testing,” *Econometrica*, 55, 251-276. · [DOI 10.2307/1913236](https://doi.org/10.2307/1913236) (2) Johansen, Soren (1991): “Estimation and hypothesis testing of cointegration vectors in the presence of linear trend,” *Econometrica*, 59, 1551-1580. · [DOI 10.2307/2938278](https://doi.org/10.2307/2938278) (3) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/GrangerLevels.lean#L51-L393)

---

### Theorem 16.18

**Depends on:** Definition 16.5

**Regime.** Vector process $Y _ t$ satisfying a $\mathop{\mathrm{VAR}}\nolimits(\infty)$ $𝑨(\mathrm{L}) Y _ t = a + e _ t$ in VECM form $\Delta Y _ t = \alpha\beta' Y _ {t-1} + \Gamma(\mathrm{L})\Delta Y _ {t-1} + a + e _ t$ with full-rank $m \times r$ matrices ${\alpha, \beta}$, root condition $\vert z\vert \geq 1 + \delta$ away from $z = 1$, $\sum _ {j=0}^\infty \Vert\Gamma _ j\Vert \lt \infty$, and full-rank $\alpha _ \perp' (𝑰 _ m - \Gamma(1))\beta _ \perp$.

**Delivers.** Converse Granger Representation Theorem: $Y _ t$ is cointegrated with cointegrating vectors $\beta$ (establishing equivalence between cointegration and VECM representation).

**Statement.**
**Theorem 16.18 Granger Representation Theorem, Part II.** Suppose that $Y _ {t}$ satisfies a $\mathop{\mathrm{VAR}}\nolimits(\infty)$ model $𝑨(\mathrm{L}) Y _ {t}=a+e _ {t}$ with VECM representation

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t}
$$

where $\beta$ and $\alpha$ are $m \times r$ and full rank. Suppose that (a) All complex solutions to $\mathop{\mathrm{det}}\nolimits(𝑨(z))=0$ are either $z=1$ or $\vert z\vert \geq 1+\delta$ for some ${\delta\gt0}$; (b) $\sum _ {j=0}^{\infty}\left\Vert\Gamma _ {j}\right\Vert\lt\infty$; (c) $\alpha _ {\perp}^{\prime}\left(𝑰 _ {m}-\Gamma(1)\right) \beta _ {\perp}$ is full rank where $\alpha _ {\perp}$ and $\beta _ {\perp}$ lie in the null spaces of $\alpha$ and $\beta$. Then $Y _ {t}$ is cointegrated with cointegrating vectors $\beta$.

**Proof.**
Write the VECM as $\Gamma^{\ast}(\mathrm{\nobreakspace L}) \Delta Y _ {t}-\alpha \beta^{\prime} Y _ {t-1}=a+e _ {t}$ where $\Gamma^{\ast}(z)=𝑰 _ {m}-\Gamma(z)$. Set $\bar{\alpha}=\alpha\left(\alpha^{\prime} \alpha\right)^{-1 / 2}$ and orthonormal $H=\left[\bar{\alpha}, \alpha _ {\perp}\right]$. Assume that $\left[\beta, \beta _ {\perp}\right]$ is orthonormal. Define $Z _ {t}=\beta^{\prime} Y _ {t}$ and $U _ {t}=\beta _ {\perp}^{\prime} \Delta Y _ {t}$. Our goal is to show that $\left(Z _ {t}, U _ {t}\right)$ is $I(0)$ which is the same as showing that $Y _ {t}$ is cointegrated with cointegrating vectors $\beta$.

Premultiplying the VECM model by $H^{\prime}$ we find the system

$$
    H^{\prime}\left(\Gamma^{\ast}(\mathrm{\nobreakspace L}) \Delta Y _ {t}-\alpha \beta^{\prime} Y _ {t-1}\right)=H^{\prime} a+H^{\prime} e _ {t} .
$$

Using the identity $𝑰 _ {m}=\beta \beta^{\prime}+\beta _ {\perp} \beta _ {\perp}^{\prime}$ we see that $\Delta Y _ {t}=\beta \Delta Z _ {t}+\beta _ {\perp} U _ {t}$. Making this substitution and setting $\bar{a}=H^{\prime} a v _ {t}=H^{\prime} e _ {t}$ we obtain the system

$$
    𝑫(\mathrm{L})\binom{Z _ {t}}{U _ {t}}=\bar{a}+v _ {t}
$$

where

$$
    𝑫(z)=\left[\begin{array}{cc}
    \bar{\alpha}^{\prime} \Gamma^{\ast}(z) \beta(1-z)-𝑰 _ {m} & \bar{\alpha}^{\prime} \Gamma^{\ast}(z) \beta _ {\perp} \cr
    \alpha _ {\perp}^{\prime} \Gamma^{\ast}(z) \beta(1-z) & \alpha _ {\perp}^{\prime} \Gamma^{\ast}(z) \beta _ {\perp}
    \end{array}\right] .
$$

We now show that this is a stationary system. First, note that

$$
    𝑫(1)=\left[\begin{array}{cc}
    -𝑰 _ {m} & \bar{\alpha}^{\prime} \Gamma^{\ast}(1) \beta _ {\perp} \cr
    0 & \alpha _ {\perp}^{\prime} \Gamma^{\ast}(1) \beta _ {\perp}
    \end{array}\right]
$$

which is full rank under the assumption that $\alpha _ {\perp}^{\prime} \Gamma^{\ast}(1) \beta _ {\perp}$ is full rank. That means that $\mathop{\mathrm{det}}\nolimits(𝑫(z))=0$ has no solutions $z=1$. Second, $𝑫(z)$ relates to $𝑨(z)$ by the relationship

$$
    𝑫(z)=H^{\prime} 𝑨(z)\left[\beta, \beta _ {\perp}(1-z)\right] .
$$

Thus the solutions $z \neq 1$ to

$$
    \mathop{\mathrm{det}}\nolimits(𝑫(z))=\mathop{\mathrm{det}}\nolimits(H) \mathop{\mathrm{det}}\nolimits(𝑨(z)) \mathop{\mathrm{det}}\nolimits\left(\left[\beta, \beta _ {\perp}(1-z)\right]\right)=0
$$

are all solutions to $\mathop{\mathrm{det}}\nolimits(𝑨(z))=0$, which all satisfy $\vert z\vert \geq 1+\delta$ by assumption. Thus $𝑫(z)$ is invertible with summable moving average coefficient matrices. This implies the VAR system for ( $Z _ {t}, U _ {t}$ ) is stationary.

As discussed above, this shows that $\left(Z _ {t}, U _ {t}\right)$ is a stationary process and hence $Y _ {t}$ is cointegrated with cointegrating vector $\beta$.

**Note (printed slip).** The commentary following the theorem states 'The condition that $\alpha _ \perp' \Gamma(1) \beta _ \perp$ is full rank is necessary', omitting $𝑰 _ m$; read $\alpha _ \perp' (𝑰 _ m - \Gamma(1)) \beta _ \perp$ as in condition (c) of the theorem.

**Note (printed slip).** In the proof, the $(1, 1)$ block of $𝑫(z)$ and $𝑫(1)$ prints $-𝑰 _ m$ (which has dimension $m \times m$ rather than $r \times r$); premultiplying $-\alpha\beta' Y _ {t-1}$ by $\bar{\alpha}' = (\alpha'\alpha)^{-1/2}\alpha'$ yields $-(\alpha'\alpha)^{1/2} z$ in $𝑫(z)$ and $-(\alpha'\alpha)^{1/2}$ in $𝑫(1)$, an $r \times r$ nonsingular matrix since $\alpha$ has full column rank $r$.

**Note (addendum).** Mathematical completion: Assume $e _ {t} \in ℝ^{m}$ is mean-zero white noise with *positive-definite* covariance matrix $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \gt 0$ (if $\Sigma = 0$, $Y _ {t}$ is deterministic and not $I(1)\text{/}I(0){}$), $0 \lt r \lt m$, and note that $\alpha _ {\perp}, \beta _ {\perp} \in ℝ^{m \times (m - r)}$ are full-column-rank matrices spanning $\ker(\alpha^{\prime})$ and $\ker(\beta^{\prime})$ ($\alpha^{\prime}\alpha _ {\perp} = 0$, $\beta^{\prime}\beta _ {\perp} = 0$). Three completions make the converse Granger Representation proof 100% rigorous (Johansen (1991, Theorem 4.1), Johansen (1995, Theorem 4.2), Lütkepohl (2005, Proposition 6.1)): (1) *Exact* $𝑫(z)$ *formula and Wiener–Lévy inversion*: Since $\Delta Y _ {t} = \beta(1 - \mathrm{L})Z _ {t} + \beta _ {\perp}U _ {t}$ and $\bar{\alpha}^{\prime}\alpha\beta^{\prime}Y _ {t-1} = (\alpha^{\prime}\alpha)^{1/2}\mathrm{L}Z _ {t}$ while $\alpha _ {\perp}^{\prime}\alpha = 0$, the $(1, 1)$ block of $𝑫(z)$ is $\bar{\alpha}^{\prime}\Gamma^{\ast}(z)\beta(1 - z) - (\alpha^{\prime}\alpha)^{1/2}z$ (an $r \times r$ matrix, evaluating at $z = 1$ to $-(\alpha^{\prime}\alpha)^{1/2}$, nonsingular since $\mathop{\mathrm{rank}}\nolimits(\alpha) = r$), where $\Gamma^{\ast}(z) := 𝑰 _ {m} - \Gamma(z)z$ (noting $\Gamma(\mathrm{L})$ in the VECM multiplies $\Delta Y _ {t-1} = \mathrm{L}\Delta Y _ {t}$, so $\Gamma^{\ast}(1) = 𝑰 _ {m} - \Gamma(1)$!). Moreover, because $𝑨(z) = \Gamma^{\ast}(z)(1 - z) - \alpha\beta^{\prime}z$ satisfies $𝑨(z)\beta = \Gamma^{\ast}(z)\beta(1 - z) - \alpha(\beta^{\prime}\beta)z = \Gamma^{\ast}(z)\beta(1 - z) - \alpha z$ (using orthonormal $[\beta, \beta _ {\perp}]$, so $\beta^{\prime}\beta = 𝑰 _ {r}$ and $\beta^{\prime}\beta _ {\perp} = 0$) and $𝑨(z)\beta _ {\perp} = \Gamma^{\ast}(z)\beta _ {\perp}(1 - z)$, we have the exact identity $H^{\prime}𝑨(z)[\beta,\thinspace \beta _ {\perp}] = 𝑫(z)\mathop{\mathrm{diag}}\nolimits(𝑰 _ {r},\thinspace (1 - z)𝑰 _ {m-r})$ (note $(1 - z)$ sits on the *right* of $𝑫(z)$, not inside $[\beta, \beta _ {\perp}(1 - z)]$!). Taking determinants for $z \ne 1$ gives $\det(H)\det(𝑨(z))\det([\beta, \beta _ {\perp}]) = (1 - z)^{m-r}\det 𝑫(z)$, so every root $z \ne 1$ of $\det 𝑫(z) = 0$ satisfies $\det 𝑨(z) = 0$, hence $\vert z\vert \ge 1 + \delta$ by (a), while at $z = 1$, $\det 𝑫(1) = \det(-(\alpha^{\prime}\alpha)^{1/2})\det(\alpha _ {\perp}^{\prime}(𝑰 _ {m} - \Gamma(1))\beta _ {\perp}) \ne 0$ by (c). Since $\sum _ {j=0}^{\infty}\Vert\Gamma _ {j}\Vert \lt \infty$ by (b), $𝑫(z)$ has absolutely summable coefficients and no roots on $\lbrace\vert z\vert \le 1\rbrace$, so by the matrix Wiener–Lévy theorem (Bhatia (2007) / Hannannan (1970), or `Theorem 15.3` for finite-order VECM) $𝑫(z)^{-1} = \sum _ {j=0}^{\infty}\Psi _ {j}z^{j}$ satisfies $\sum _ {j=0}^{\infty}\Vert\Psi _ {j}\Vert \lt \infty$. (2) *Full-rank* $I(0)$ *(not merely stationarity!)*: `Definition 16.5` requires $(Z _ {t}, U _ {t})$ to have *positive-definite* long-run covariance (`Definition 16.3`): from $(Z _ {t}^{\prime}, U _ {t}^{\prime})^{\prime} = 𝑫(1)^{-1}\bar{a} + 𝑫(\mathrm{L})^{-1}H^{\prime}e _ {t}$, its long-run covariance matrix is $𝑫(1)^{-1}H^{\prime}\Sigma H𝑫(1)^{-1\prime} \gt 0$ because $\det 𝑫(1) \ne 0$, $H$ is orthogonal, and ${\Sigma \gt 0}$! Explicitly inverting upper-block-triangular $𝑫(1)$ also yields Johansen's closed-form common-trends impact matrix $\Theta(1) = \boldsymbol{\Xi} := \beta _ {\perp}\bigl[\alpha _ {\perp}^{\prime}(𝑰 _ {m} - \Gamma(1))\beta _ {\perp}\bigr]^{-1}\alpha _ {\perp}^{\prime}$ (Lütkepohl (2005, Proposition 6.1)). (3) *Counterexample when condition (c) fails (*$I(2)$ *trap)*: In $m = 2, r = 1$ with $\alpha = (-1, 0)^{\prime}$, $\beta = (1, 0)^{\prime}$, $\Gamma(z) = \bigl[\substack{0\cr 0}\mkern4mu \substack{-1\cr 1}\bigr]$ ($p = 2$: $\Delta Y _ {1t} = -Y _ {1,t-1} + \Delta Y _ {2,t-1} + e _ {1t}$, $\Delta^{2}Y _ {2t} = e _ {2t}$), $\alpha _ {\perp} = \beta _ {\perp} = (0, 1)^{\prime}$ gives $\alpha _ {\perp}^{\prime}(𝑰 _ {2} - \Gamma(1))\beta _ {\perp} = 0$, and $Y _ {2t} \sim I(2)$ while $Y _ {1t} = \Delta Y _ {2,t-1} + I(0) \sim I(1)$, violating cointegration under `Definition 16.5`! **Solution-selection correction.** The inverse-filter step selects the bounded causal solution of the rotated system. A two-sided version can impose a uniform $L^2$ bound on the pair $(\beta^\prime Y _ t,\beta _ \perp^\prime\Delta Y _ t)$, which eliminates homogeneous solutions of the stable rotated recurrence. For a counterexample to the unrestricted recurrence, take $m=2$, $r=1$, $\alpha=-e _ 1/2$, $\beta=e _ 1$, $\alpha _ \perp=\beta _ \perp=e _ 2$, $\Gamma=0$, and $a=0$. With iid centered identity-covariance innovations $\xi _ t$, set $Y _ {1t}=\sum _ {j\ge0}2^{-j}\xi _ {1,t-j}+2^{-t}$ and let $Y _ {2t}$ be the bilateral integral of $\xi _ {2t}$ anchored at zero. The determinant is $(1-z/2)(1-z)$ and the complementary matrix equals one. Each $Y _ t$ is square-integrable, yet $𝔼[\beta^\prime Y _ t]=2^{-t}$, so the required stationary block fails.

**Note.** Section 16.17 Cointegration. Source passage: Ch_16/Ch_16.md, lines 1037-1043; proof lines 1626-1672; manuscript p. 582.

**Note (references).** (1) Bhatia, Rajendra (2007): *Positive Definite Matrices*, Princeton University Press. · [DOI 10.1515/9781400827787](https://doi.org/10.1515/9781400827787) · [ISBN 0-691-12918-5](https://openlibrary.org/books/OL7759342M) (2) Hannan, Edward J. (1970): *Multiple Time Series*, Wiley. · [DOI 10.1002/9780470316429](https://doi.org/10.1002/9780470316429) · [ISBN 0-471-34805-8](https://openlibrary.org/isbn/0471348058) (3) Johansen, Soren (1991): “Estimation and hypothesis testing of cointegration vectors in the presence of linear trend,” *Econometrica*, 59, 1551-1580. · [DOI 10.2307/2938278](https://doi.org/10.2307/2938278) (4) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (5) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch16/GrangerVECM.lean#L53-L212). Added: the rotated process is the bounded stationary solution of its recursion. The recursion alone also has a solution with a deterministic part whose mean changes over time.

---

[Previous part](part_05.md) · [Next part](part_07.md)
