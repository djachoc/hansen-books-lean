[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.16

**Depends on:** Definition 14.1, Definition 14.2, Definition (14.14 linear projection onto infinite past history), Theorem 14.2

**Regime.** covariance stationary scalar Y_t in R (plus strict stationarity for the final assertion)

**Delivers.** orthogonal projection decomposition Y_t = P\_{t-1}[Y_t] + e_t with mean-zero serially uncorrelated finite-variance error e_t (and strict stationarity of e_t when Y_t is strictly stationary)

**Statement.**
**Theorem 14.16** If $Y _ {t} \in ℝ$ is covariance stationary it has the projection equation

$$
    Y _ {t}=𝒫 _ {t-1}\left[Y _ {t}\right]+e _ {t} .
$$

The projection error $e _ {t}$ satisfies

$$
    \begin{aligned}
    𝔼\left[e _ {t}\right] & =0 \cr
    𝔼\left[e _ {t-j} e _ {t}\right] & =0 \quad j \geq 1
    \end{aligned}
$$

and

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

If $Y _ {t}$ is strictly stationary then $e _ {t}$ is strictly stationary.

**Referenced equations:**

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

**Proof.**
The projection error is mean zero, has finite variance $\sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty$, and is serially uncorrelated. By Theorem 14.2, if $Y _ {t}$ is strictly stationary then $𝒫 _ {t-1}\left[Y _ {t}\right]$ and $e _ {t}$ are strictly stationary.

The property (14.18) implies that the projection errors are serially uncorrelated. We state these results formally.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.16): Assume $(Y _ t) _ {t \in ℤ}$ is scalar covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$, mean $\mu$, autocovariance $\gamma(k){}$) and define $e _ t := Y _ t - 𝒫 _ {t-1}[Y _ t] \in L^2(\Omega, ℱ, ℙ)$ via Hilbert-space orthogonal projection onto $ℳ _ {t-1} = \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ {t-k} : k \ge 1\rbrace)$ (Brockwell and Davis (1991, Theorem 2.3.1)). (1)–(2) *Zero mean and serial uncorrelatedness*: Because $e _ t \perp ℳ _ {t-1}$ and $1 \in ℳ _ {t-1}$, $𝔼[e _ t] = \langle e _ t, 1 \rangle = 0$. For every integer $k \ge 1$, we have $Y _ {t-k} \in ℳ _ {t-1}$ and $ℳ _ {t-k-1} \subseteq ℳ _ {t-1}$, so $𝒫 _ {t-k-1}[Y _ {t-k}] \in ℳ _ {t-1}$ and therefore $e _ {t-k} = Y _ {t-k} - 𝒫 _ {t-k-1}[Y _ {t-k}] \in ℳ _ {t-1}$; orthogonality $e _ t \perp ℳ _ {t-1}$ immediately gives $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 𝔼[e _ t e _ {t-k}] = 0$ for all $k \ge 1$ (and by symmetry for all $k \le -1$). (3) *Finite time-invariant variance*: For each $p \ge 1$, let $ℳ _ {t-1}^{(p)} := \mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-1}, \dots, Y _ {t-p}\rbrace$ and $e _ t^{(p)} := Y _ t - 𝒫 _ {ℳ _ {t-1}^{(p)}}[Y _ t]$. Since $\bigcup _ {p=1}^\infty ℳ _ {t-1}^{(p)}$ is dense in $ℳ _ {t-1}$, monotone subspace approximation in Hilbert space gives $\Vert e _ t^{(p)} - e _ t\Vert _ {L^2} \to 0$ as $p \to \infty$. By covariance stationarity of $Y _ t$, the finite-dimensional Gram matrix of $(1, Y _ {t-1}, \dots, Y _ {t-p})'$ and cross-moments with $Y _ t$ depend only on $\mu, \gamma(0), \dots, \gamma(p)$ and not on $t$; using the deterministic Moore-Penrose minimum-norm coefficient vector $c^{(p)} \in ℝ^{p+1}$ gives $e _ t^{(p)} = Y _ t - c _ 0^{(p)} - \sum _ {j=1}^p c _ j^{(p)}Y _ {t-j}$ with variance $\sigma _ p^2 := 𝔼[(e _ t^{(p)})^2]$ independent of $t$. Passing to the $L^2$ limit yields $\sigma^2 := 𝔼[e _ t^2] = \lim _ {p \to \infty} \sigma _ p^2$ independent of $t$, and by Pythagoras's theorem on $Y _ t - \mu = (𝒫 _ {t-1}[Y _ t] - \mu) + e _ t$, $0 \le \sigma^2 \le 𝔼[(Y _ t - \mu)^2] = \gamma(0) \lt \infty$. (4)–(5) *Strict stationarity and ergodicity*: In parts 4 and 5, $(Y _ t) _ {t \in ℤ}$ must still satisfy $𝔼[Y _ t^2] \lt \infty$ in addition to strict stationarity (otherwise $𝒫 _ {t-1}[Y _ t]$ is undefined, e.g., i.i.d. Cauchy). Since $\Vert e _ 0^{(p)} - e _ 0\Vert _ {L^2} \to 0$, choose a deterministic subsequence $p _ r \uparrow \infty$ with $\sum _ {r=1}^\infty \Vert e _ 0^{(p _ r)} - e _ 0\Vert _ {L^2}^2 \lt \infty$, so $e _ 0^{(p _ r)} \to e _ 0$ $ℙ$-a.s.; by strict stationarity of $Y _ t$, $(Y _ t, Y _ {t-1}, \dots) \stackrel{d}{=} (Y _ 0, Y _ {-1}, \dots)$ implies $\sum _ {r=1}^\infty \Vert e _ t^{(p _ r)} - e _ t\Vert _ {L^2}^2 \lt \infty$ and hence $e _ t^{(p _ r)} \to e _ t$ $ℙ$-a.s. for every $t \in ℤ$. Defining the single Borel-measurable function $\phi : ℝ^{ℕ _ 0} \to ℝ$ by $\phi(u _ 0, u _ 1, \dots) := \limsup _ {r \to \infty} (u _ 0 - c _ 0^{(p _ r)} - \sum _ {j=1}^{p _ r} c _ j^{(p _ r)}u _ j)$ when this limit exists finitely and ${0}$ otherwise, on a full-measure event $\bigcap _ {t \in ℤ} \Omega _ t$ we have $e _ t = \phi(Y _ t, Y _ {t-1}, \dots)$ for all $t \in ℤ$, so `Theorem 14.2` proves strict stationarity in part 4 and `Theorem 14.5` proves ergodicity in part 5.

**Note.** Justified immediately prior to the theorem box from the Hilbert space projection theorem (citing Theorem 2.3.1 of Brockwell and Davis, 1991) and Theorem 14.2. Section 14.14 Linear Projection. Source passage: Ch_14/Ch_14.md, lines 572-593; proof lines 568-570; manuscript p. 461.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/InnovationLaw.lean#L88-L129)
