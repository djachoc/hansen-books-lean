[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 5 of 9

### Theorem 14.19

**Depends on:** Definition 14.1, Definition 14.3, Definition 14.6, Definition 14.7, Definition (14.16 deterministic component and non-deterministic process), Theorem 14.18

**Regime.** covariance stationary non-deterministic scalar Y_t with Wold polynomial satisfying &#124;b(z)&#124; >= delta > 0 for all complex &#124;z&#124; <= 1 and sum\_{j=0}^infty (sum\_{k=0}^infty k^s b\_{j+k})^2 < infty for some integer s >= 0

**Delivers.** convergent infinite-order autoregressive representation Y_t = mu + sum\_{j=1}^infty a_j Y\_{t-j} + e_t with sum k^s &#124;a_k&#124; < infty

**Statement.**
**Theorem 14.19** If $Y _ {t}$ is covariance stationary, non-deterministic, with Wold representation $Y _ {t}=b(\mathrm{\nobreakspace L}) e _ {t}$, such that $\vert b(z)\vert \geq \delta\gt0$ for all complex $\vert z\vert \leq 1$, and for some integer $s \geq 0$ the Wold coefficients satisfy $\sum _ {j=0}^{\infty}\left(\sum _ {k=0}^{\infty} k^{s} b _ {j+k}\right)^{2}\lt\infty$, then $Y _ {t}$ has the representation

$$
    Y _ {t}=\mu+\sum _ {j=1}^{\infty} a _ {j} Y _ {t-j}+e _ {t} \qquad (14.23)
$$

for some coefficients $\mu$ and $a _ {j}$. The coefficients satisfy $\sum _ {k=0}^{\infty} k^{s}\left\vert a _ {k}\right\vert\lt\infty$ so (14.23) is convergent.

**Proof.** Not proved in source. The book says: "Theorem 14.19 is attributed to Wiener and Masani (1958). For a recent treatment and proof see Corollary 6.1.17 of Politis and McElroy (2020)."

**Note (printed slip).** The final summability condition prints lower index $k=0$ in $\sum _ {k=0}^{\infty} k^{s}\vert a _ {k}\vert \lt \infty$, whereas (14.23) defines $a _ {j}$ for $j \geq 1$; read $\sum _ {k=1}^{\infty} k^{s}\vert a _ {k}\vert \lt \infty$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.19): Two exact clarifications are needed before the proof (matching `Theorem 15.3`, Wiener and Masani (1958), Rudin (1991, Theorem 11.5), and Politis and McElroy (2020, Corollary 6.1.17)): (1) *Mean / intercept adjustment*: Writing $Y _ t = b(\mathrm{L})e _ t$ implicitly sets $\mu = 𝔼[Y _ t] = 0$ (yielding $\alpha _ 0 = 0$); if $Y _ t = \mu + b(\mathrm{L})e _ t$ is purely non-deterministic with mean ${\mu \ne 0}$, applying $a(\mathrm{L}) = 1 - \sum _ {k=1}^\infty a _ k \mathrm{L}^k$ yields $a(\mathrm{L})Y _ t = \alpha _ 0 + e _ t$ with intercept $\alpha _ 0 = a(1)\mu = b(1)^{-1}\mu$. (2) *Absolute values inside the summability condition*: In the printed condition $\sum _ {j=0}^\infty (\sum _ {k=0}^\infty k^s b _ {j+k})^2 \lt \infty$, at $s = 0$ ($0^0 := 1$) placing absolute values *outside* the inner sum allows alternating/Fejér sign cancellation where $\sum _ {j=0}^\infty \vert\sum _ {k=0}^\infty b _ {j+k}\vert^2 \lt \infty$ and $\vert b(z)\vert \ge \delta \gt 0$ on $\vert z\vert \le 1$ hold while $\sum _ {k=0}^\infty \vert b _ k\vert = \infty$, falsifying $\sum _ {k=1}^\infty \vert a _ k\vert \lt \infty$ by Wiener's ${1}/f$ theorem (Rudin (1991, Theorem 11.6); see the explicit Fejér-polynomial counterexample recorded in `Theorem 15.3`). Placing absolute values *inside*—specifically requiring weighted absolute summability $\sum _ {k=0}^\infty (1 + k)^s \vert b _ k\vert \lt \infty$ for $s \ge 0$ (which automatically follows from the $j = 0$ term of $\sum _ {j=0}^\infty (\sum _ {k=0}^\infty (1 + k)^s \vert b _ {j+k}\vert)^2 \lt \infty$, and equals $1 + \sum _ {k=1}^\infty k^s \vert b _ k\vert \lt \infty$ up to constants $[1, 2^s]$)—makes $b(z) = \sum _ {k=0}^\infty b _ k z^k$ well-defined and continuous on the closed unit disk $\overline{𝔻} := \lbrace z \in ℂ : \vert z\vert \le 1\rbrace$ and yields the following complete self-contained Banach-algebra proof. *Proof*: Fix $s \ge 0$ and define sub-multiplicative weights $w _ k := (1 + k)^s$ ($w _ 0 = 1$, and $1 + j + \ell \le (1 + j)(1 + \ell) \implies w _ {j+\ell} \le w _ j w _ \ell$ for all $j, \ell \ge 0$). Let $𝒲 _ s$ be the commutative unital complex Banach algebra of formal power series $f(z) = \sum _ {k=0}^\infty f _ k z^k$ with finite norm $\Vert f\Vert _ {𝒲 _ s} := \sum _ {k=0}^\infty w _ k \vert f _ k\vert \lt \infty$ under Cauchy multiplication $(fg) _ n = \sum _ {j=0}^n f _ j g _ {n-j}$ (sub-multiplicativity $\Vert fg\Vert _ {𝒲 _ s} \le \Vert f\Vert _ {𝒲 _ s}\Vert g\Vert _ {𝒲 _ s}$ follows from $w _ {j+n-j} \le w _ j w _ {n-j}$, and completeness matches $\ell^1(ℕ _ 0, w){}$). By assumption $b \in 𝒲 _ s$ with $b _ 0 = 1$ and $b _ k \in ℝ$. Let $\varphi : 𝒲 _ s \to ℂ$ be any nonzero multiplicative linear functional (complex homomorphism; Rudin (1991, Theorem 11.5)), so $\vert\varphi(f)\vert \le \Vert f\Vert _ {𝒲 _ s}$. Letting $Z(z) := z \in 𝒲 _ s$ and $z _ 0 := \varphi(Z) \in ℂ$, multiplicativity gives $\vert z _ 0\vert^n = \vert\varphi(Z^n)\vert \le \Vert Z^n\Vert _ {𝒲 _ s} = (1 + n)^s$ for every integer $n \ge 1$, so $\vert z _ 0\vert \le \lim _ {n \to \infty} (1 + n)^{s/n} = 1$, i.e., $z _ 0 \in \overline{𝔻}$. Because $\sum _ {k=0}^N b _ k Z^k \to b$ in $\Vert\cdot\Vert _ {𝒲 _ s}$ and $\varphi$ is continuous, $\varphi(b) = \sum _ {k=0}^\infty b _ k z _ 0^k = b(z _ 0)$. Since $\vert b(z _ 0)\vert \ge \delta \gt 0$ on $\overline{𝔻}$, $\varphi(b) \ne 0$ for every complex homomorphism $\varphi$ on $𝒲 _ s$; by Gelfand's theorem on maximal ideals in commutative Banach algebras (Rudin (1991, Theorem 11.5)), $b$ is invertible in $𝒲 _ s$! Writing $a := b^{-1} \in 𝒲 _ s$ as $a(z) = a _ 0 - \sum _ {k=1}^\infty a _ k z^k$, evaluating $a(0)b(0) = 1$ with $b(0) = 1$ gives $a _ 0 = 1$, complex conjugation uniqueness $\overline{a(\bar{z})}b(z) = \overline{a(\bar{z})b(\bar{z})} = 1$ forces $a _ k \in ℝ$, and $a \in 𝒲 _ s$ gives $\sum _ {k=1}^\infty k^s \vert a _ k\vert \le \Vert a\Vert _ {𝒲 _ s} \lt \infty$ (in particular $\sum _ {k=1}^\infty \vert a _ k\vert \lt \infty$ since $s \ge 0$). Finally, for $Y _ t = \mu + \sum _ {j=0}^\infty b _ j e _ {t-j}$ with $e _ t \sim \mathrm{WN}(0, \sigma^2)$, Minkowski's inequality in $L^2$ gives $\sum _ {k=1}^\infty \vert a _ k\vert\Vert Y _ {t-k} - \mu\Vert _ {L^2} = \Vert Y _ 0 - \mu\Vert _ {L^2}\sum _ {k=1}^\infty \vert a _ k\vert \lt \infty$; substituting $Y _ {t-k} - \mu = \sum _ {j=0}^\infty b _ j e _ {t-k-j}$ and applying Fubini's theorem to the absolutely summable Cauchy product coefficients $c _ 0 = b _ 0 = 1$ and $c _ m = b _ m - \sum _ {k=1}^m a _ k b _ {m-k} = 0$ ($m \ge 1$) from $a(z)b(z) = 1$ yields $(Y _ t - \mu) - \sum _ {k=1}^\infty a _ k(Y _ {t-k} - \mu) = e _ t$ in $L^2$, i.e., $a(\mathrm{L})Y _ t = a(1)\mu + e _ t$.

**Note.** Section 14.18 Autoregressive Wold Representation. Source passage: Ch_14/Ch_14.md, lines 678-684; manuscript p. 463.

**Note (references).** (1) Politis, Dimitris N. and Tucker S. McElroy (2020): *Time Series: A First Course with Bootstrap Starter*, Chapman-Hall/CRC Press. · [DOI 10.1201/9780429109553](https://doi.org/10.1201/9780429109553) (2) Rudin, Walter (1991): *Functional Analysis*, Second Edition, McGraw-Hill. · [ISBN 0-07-054236-8](https://openlibrary.org/isbn/0070542368) (3) Wiener, Nobert and Pesi R. Masani (1958): “The prediction theory of multivariate stochastic processes, II,” *Acta Mathematica*, 99, 93-137. · [DOI 10.1007/BF02392423](https://doi.org/10.1007/BF02392423)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AutoregressiveWold.lean#L119-L178)

---

### Definition (14.18 infinite-order autoregressive representation and polynomial roots)

**Depends on:** Definition 14.7

**Statement.**
Equation (14.23) is known as an infinite-order **autoregressive** representation with autoregressive coefficients $a _ {j}$.

A solution to the equation $b(z)=0$ is a **root** of the polynomial $b(z)$. The assumption $\vert b(z)\vert\gt0$ for $\vert z\vert \leq 1$ means that the roots of $b(z)$ lie outside the unit circle $\vert z\vert=1$ (the circle in the complex plane with radius one). Theorem 14.19 makes the stronger restriction that $\vert b(z)\vert$ is bounded away from 0 for $z$ on or within the unit circle. The need for this strengthening is less intuitive but essentially excludes the possibility of an infinite number of roots outside but arbitrarily close to the unit circle. The summability assumption on the Wold coefficients ensures convergence of the autoregressive coefficients $a _ {j}$.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {j=1}^{\infty} a _ {j} Y _ {t-j}+e _ {t} \qquad (14.23)
$$

**Note (addendum).** Mathematical completion: Distinguish finite-degree polynomials from infinite power series on the closed unit disk $\overline{𝔻} = \lbrace z \in ℂ : \vert z\vert \le 1\rbrace$. For a finite polynomial $b(z) = 1 + b _ 1 z + \cdots + b _ q z^q$ ($b _ q \ne 0$), by the Fundamental Theorem of Algebra $b(z) = \prod _ {j=1}^q (1 - z/z _ j)$ where $z _ 1, \dots, z _ q \in ℂ \setminus \lbrace0\rbrace$ are all complex roots of $b(z) = 0$; since $b$ is continuous and $\overline{𝔻}$ is compact, the Extreme Value Theorem implies $(\exists \delta \gt 0,\thinspace \forall \vert z\vert \le 1,\thinspace \vert b(z)\vert \ge \delta) \iff (\forall \vert z\vert \le 1,\thinspace b(z) \ne 0) \iff \min _ {1 \le j \le q} \vert z _ j\vert \gt 1$ ("all roots lie strictly outside the unit circle"). For an infinite series $b(z) = \sum _ {k=0}^\infty b _ k z^k$ with $\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$, $b$ is continuous on compact $\overline{𝔻}$ and analytic on $\vert z\vert \lt 1$, so $\vert b(z)\vert \ge \delta \gt 0$ on $\overline{𝔻}$ is again equivalent to $b(z) \ne 0$ for all $\vert z\vert \le 1$.

**Note.** Section 14.18 Autoregressive Wold Representation. Source passage: Ch_14/Ch_14.md, lines 686-688; manuscript p. 463.

---

### Definition (14.20 MA(1) and MA(q) processes)

**Depends on:** Definition 14.2, Definition 14.6, Definition (14.7 ergodicity)

**Statement.**
The **first-order moving average process**, denoted **MA(1)**, is

$$
    Y _ {t}=\mu+e _ {t}+\theta e _ {t-1}
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process with $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\sigma^{2}$. The model is called a "moving average" because $Y _ {t}$ is a weighted average of the shocks $e _ {t}$ and $e _ {t-1}$.

The **q**$^{t h}$**-order moving average process**, denoted **MA(q)**, is

$$
    Y _ {t}=\mu+\theta _ {0} e _ {t}+\theta _ {1} e _ {t-1}+\theta _ {2} e _ {t-2}+\cdots+\theta _ {q} e _ {t-q}
$$

where $\theta _ {0}=1$.

**Note (addendum).** Mathematical completion: For any parameters $\mu, \theta _ 1, \dots, \theta _ q \in ℝ$ (with NO root or magnitude restrictions required for stationarity!) and weak white noise $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`), the finite sum $Y _ t = \mu + e _ t + \sum _ {j=1}^q \theta _ j e _ {t-j}$ is well-defined pointwise on $\Omega$, belongs to $L^2(\Omega, ℱ, ℙ)$, and is covariance stationary (`Result (14.20 moments of MA(1) and MA(q) processes)`); if in addition $(e _ t) _ {t \in ℤ}$ is strictly stationary (and ergodic), e.g. i.i.d. $(0, \sigma^2)$, then $(Y _ t) _ {t \in ℤ}$ is also strictly stationary (and ergodic) by `Theorem 14.2` (`Theorem 14.5`) and $\alpha$-mixing with $\alpha _ Y(\ell) = 0$ for all $\ell \ge q + 1$ ($q$-dependent) when $(e _ t)$ is i.i.d. (`Theorem 14.12`).

**Note.** Section 14.20 Moving Average Processes. Source passage: Ch_14/Ch_14.md, lines 714-720, 738-744; manuscript p. 464-465.

---

### Result (14.20 moments of MA(1) and MA(q) processes)

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition (14.20 MA(1) and MA(q) processes), Theorem 14.5

**Regime.** MA(1) or MA(q) process driven by strictly stationary and ergodic white noise e_t with var[e_t] = sigma^2

**Delivers.** closed-form mean, variance, autocovariances, and autocorrelations (vanishing beyond lag q), plus strict stationarity and ergodicity

**Statement.**
It is straightforward to calculate that a MA(1) has the following moments.

$$
    \begin{aligned}
    𝔼\left[Y _ {t}\right] & =\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] & =\left(1+\theta^{2}\right) \sigma^{2} \cr
    \gamma(1) & =\theta \sigma^{2} \cr
    \rho(1) & =\frac{\theta}{1+\theta^{2}} \cr
    \gamma(k) & =\rho(k)=0, \quad k \geq 2 .
    \end{aligned}
$$

Thus the MA(1) process has a non-zero first autocorrelation with the remainder zero.

It is straightforward to calculate that a MA(q) has the following moments.

$$
    \begin{aligned}
    𝔼\left[Y _ {t}\right] & =\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] & =\left(\sum _ {j=0}^{q} \mkern0mu \theta _ {j}^{2}\right) \sigma^{2} \cr
    \gamma(k) & =\left(\sum _ {j=0}^{q-k} \theta _ {j+k} \theta _ {j}\right) \sigma^{2}, \quad k \leq q \cr
    \rho(k) & =\frac{\sum _ {j=0}^{q-k} \theta _ {j+k} \theta _ {j}}{\sum _ {j=0}^{q} \theta _ {j}^{2}} \cr
    \gamma(k) & =\rho(k)=0, \quad k\gt q .
    \end{aligned}
$$

In particular, a MA(q) has $q$ non-zero autocorrelations with the remainder zero.

A MA(q) process $Y _ {t}$ is strictly stationary and ergodic.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion: Assume $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`) and set $\theta _ 0 := 1$ and $\theta _ j := 0$ for $j \lt 0$ or $j \gt q$, so $Y _ t - \mu = \sum _ {j=0}^q \theta _ j e _ {t-j}$. By linearity of expectation and $𝔼[e _ {t-j}] = 0$, $𝔼[Y _ t] = \mu + \sum _ {j=0}^q \theta _ j 𝔼[e _ {t-j}] = \mu$. For any $k \ge 0$, bilinearity of covariance and $𝔼[e _ {t-i}e _ {t-k-j}] = \sigma^2 \mathbb{1} _ {\lbrace i = k + j\rbrace}$ yield $\gamma(k) = 𝔼\big[\big(\sum _ {i=0}^q \theta _ i e _ {t-i}\big)\big(\sum _ {j=0}^q \theta _ j e _ {t-k-j}\big)\big] = \sum _ {j=0}^{q-k} \theta _ {j+k}\theta _ j \sigma^2$ for $0 \le k \le q$ (giving $\gamma(0) = \sigma^2(1 + \sum _ {j=1}^q \theta _ j^2)$ at $k = 0$, and for $q = 1$: $\gamma(0) = \sigma^2(1 + \theta^2)$, $\gamma(1) = \sigma^2\theta$) and $\gamma(k) = 0$ for $k \gt q$ (since $i \le q \lt k + j$ for all $0 \le i, j \le q$), with $\gamma(-k) = \gamma(k)$ by symmetry. Note that the autocorrelation formulas $\rho(1) = \frac{\theta}{1 + \theta^2}$ (attaining its global extrema $\pm \frac{1}{2}$ at $\theta = \pm 1$ since $(1 - \vert\theta\vert)^2 \ge 0 \iff \frac{\vert\theta\vert}{1 + \theta^2} \le \frac{1}{2}$!) and $\rho(k) = \frac{\sum _ {j=0}^{q-k} \theta _ {j+k}\theta _ j}{1 + \sum _ {j=1}^q \theta _ j^2}$ additionally require $\sigma^2 \gt 0$ so $\gamma(0) \gt 0$.

**Note.** Section 14.20 Moving Average Processes. Source passage: Ch_14/Ch_14.md, lines 722-734, 745-759; manuscript p. 464-465.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MovingAverage.lean#L55-L110)

---

### Definition (14.21 infinite-order moving average process)

**Depends on:** Definition 14.2, Definition 14.6, Definition (14.7 ergodicity)

**Statement.**
An **infinite-order moving average process**, denoted **MA(**$\infty$**)**, also known as a **linear process**, is

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \theta _ {j} e _ {t-j} \qquad (14.24)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process, $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\sigma^{2}$, and $\sum _ {j=0}^{\infty}\left\vert\theta _ {j}\right\vert\lt\infty$.

**Note (addendum).** Mathematical completion: Under weak white noise $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`) with $\theta _ 0 := 1$, the square-summability condition $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$ is both necessary (when $\sigma^2 \gt 0$) and sufficient for the partial sums $S _ {t,N} := \mu + \sum _ {j=0}^N \theta _ j e _ {t-j}$ to converge in $L^2(\Omega, ℱ, ℙ)$: for $N \gt M \ge 0$, pairwise uncorrelatedness of $(e _ s)$ gives $𝔼[(S _ {t,N} - S _ {t,M})^2] = \sigma^2 \sum _ {j=M+1}^N \theta _ j^2 \to 0$ iff $\sigma^2 = 0$ or $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$, so completeness of $L^2$ yields a unique $L^2$-limit $Y _ t = \mu + \sum _ {j=0}^\infty \theta _ j e _ {t-j}$. Note that if $(e _ t) _ {t \in ℤ}$ are mutually independent with $𝔼[e _ t] = 0$ and $\mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, Kolmogorov's Two-Series Theorem additionally upgrades $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$ to $ℙ$-almost-sure convergence of $S _ {t,N}$, whereas under mere weak white noise without independence, pointwise a.s. convergence is guaranteed under the stronger absolute summability $\sum _ {j=0}^\infty \vert\theta _ j\vert \lt \infty$ (`Theorem 14.3`).

**Note.** Section 14.21 Infinite-Order Moving Average Process. Source passage: Ch_14/Ch_14.md, lines 770-776; manuscript p. 465-466.

---

### Result (14.21 moments of infinite-order moving average process)

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition (14.21 infinite-order moving average process), Theorem 14.6

**Regime.** MA(infty) linear process (14.24) with strictly stationary and ergodic white noise e_t, var[e_t] = sigma^2, and sum\_{j=0}^infty &#124;theta_j&#124; < infty

**Delivers.** strict stationarity, ergodicity, and closed-form mean, variance, autocovariances, and autocorrelations

**Statement.**
From Theorem 14.6, $Y _ {t}$ is strictly stationary and ergodic. A linear process has the following moments:

$$
    \begin{aligned}
    𝔼\left[Y _ {t}\right] & =\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] & =\left(\sum _ {j=0}^{\infty} \mkern0mu \theta _ {j}^{2}\right) \sigma^{2} \cr
    \gamma(k) & =\left(\sum _ {j=0}^{\infty} \theta _ {j+k} \theta _ {j}\right) \sigma^{2} \cr
    \rho(k) & =\frac{\sum _ {j=0}^{\infty} \theta _ {j+k} \theta _ {j}}{\sum _ {j=0}^{\infty} \theta _ {j}^{2}} .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \theta _ {j} e _ {t-j} \qquad (14.24)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion: Assume $e _ t \sim \mathrm{WN}(0, \sigma^2)$ and $\sum _ {j=0}^\infty \theta _ j^2 \lt \infty$ ($\theta _ 0 := 1$), and let $S _ {t,N} := \mu + \sum _ {j=0}^N \theta _ j e _ {t-j} \xrightarrow{L^2} Y _ t$ as $N \to \infty$ (Brockwell and Davis (1991, Proposition 3.1.2) and Brockwell and Davis (1991, Theorem 3.2.1)). Because the $L^2$ inner product $(U, V) \mapsto 𝔼[UV]$ is continuous on $L^2 \times L^2$, we may pass $N \to \infty$ inside expectations: $𝔼[Y _ t] = \lim _ {N \to \infty} 𝔼[S _ {t,N}] = \mu$, and for every $k \ge 0$, $\gamma(k) = 𝔼[(Y _ t - \mu)(Y _ {t-k} - \mu)] = \lim _ {N \to \infty} 𝔼[(S _ {t,N} - \mu)(S _ {t-k,N} - \mu)] = \lim _ {N \to \infty} \sigma^2 \sum _ {j=0}^{N-k} \theta _ {j+k}\theta _ j = \sigma^2 \sum _ {j=0}^\infty \theta _ {j+k}\theta _ j$, where the series converges absolutely by Cauchy-Schwarz on $\ell^2(ℕ _ 0)$: $\sum _ {j=0}^\infty \vert\theta _ {j+k}\theta _ j\vert \le \big(\sum _ {j=0}^\infty \theta _ {j+k}^2\big)^{1/2}\big(\sum _ {j=0}^\infty \theta _ j^2\big)^{1/2} \le \sum _ {j=0}^\infty \theta _ j^2 \lt \infty$! Setting $k = 0$ gives $\gamma(0) = \sigma^2 \sum _ {j=0}^\infty \theta _ j^2$, and assuming $\sigma^2 \gt 0$ so $\gamma(0) \gt 0$, dividing by $\gamma(0)$ gives $\rho(k) = \frac{\sum _ {j=0}^\infty \theta _ {j+k}\theta _ j}{\sum _ {j=0}^\infty \theta _ j^2}$. Furthermore, if the stronger absolute-summability condition $\sum _ {j=0}^\infty \vert\theta _ j\vert \lt \infty$ holds, Tonelli's theorem on $ℤ \times ℕ _ 0$ gives $\sum _ {k=-\infty}^\infty \vert\gamma(k)\vert \le \sigma^2 \sum _ {k=-\infty}^\infty \sum _ {j=0}^\infty \vert\theta _ {j+\vert k\vert}\vert\vert\theta _ j\vert = \sigma^2 \big(\sum _ {j=0}^\infty \vert\theta _ j\vert\big)^2 \lt \infty$, and Fubini's theorem together with `Result (14.8 variance of sample mean under stationarity)` yields the exact Beveridge-Nelson long-run variance identity $\Omega = \lim _ {n \to \infty} n\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] = \sum _ {k=-\infty}^\infty \gamma(k) = \sigma^2 \sum _ {j=0}^\infty \theta _ j \sum _ {m=0}^\infty \theta _ m = \sigma^2 \big(\sum _ {j=0}^\infty \theta _ j\big)^2 = \sigma^2 \theta(1)^2$.

**Note.** Section 14.21 Infinite-Order Moving Average Process. Source passage: Ch_14/Ch_14.md, lines 777-786; manuscript p. 466.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L129-L181). Also: [`result_14_21_moments_infinite_order_moving_ae_eq`](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L183-L203), [`result_14_21_moments_infinite_order_moving_of_linearProcess`](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L206-L276)

---

### Definition (14.22 AR(1) process and autoregressive polynomial)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity)

**Statement.**
The **first-order autoregressive process**, denoted **AR(1)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process with $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\sigma^{2}$. The AR(1) model is probably the single most important model in econometric time series analysis.

We can also express the AR(1) process using the lag operator notation:

$$
    \left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right) Y _ {t}=\alpha _ {0}+e _ {t} . \qquad (14.28)
$$

We can write this as $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+e _ {t}$ where $\alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}$. We call $\alpha(z)=1-\alpha _ {1} z$ the **autoregressive polynomial** of $Y _ {t}$.

**Note (addendum).** Mathematical completion: In Lean 4 one must distinguish between the *difference equation* $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$ ($t \in ℤ$) and a *stochastic process* solving it (Brockwell and Davis (1991, Section 3.1)): without a stationarity or initial-condition constraint, the difference equation on $ℤ$ is underdetermined whenever $\alpha _ 1 \ne 0$, because adding any homogeneous term $C\alpha _ 1^t$ ($C$ an arbitrary random variable) to a solution $Y _ t$ yields another solution $Y _ t + C\alpha _ 1^t$ of the exact same equation! Imposing stationarity (`Theorem 14.21` when $\vert\alpha _ 1\vert \lt 1$) eliminates all homogeneous modes $C\alpha _ 1^t \ne 0$ and selects a $ℙ$-a.s. unique causal stationary solution $Y _ t = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$; conversely, when $\vert\alpha _ 1\vert \gt 1$ and $𝔼\vert e _ t\vert \lt \infty$, a unique stationary solution STILL exists on $ℤ$, namely the *non-causal* future-looking expansion $Y _ t = -\frac{\alpha _ 0}{\alpha _ 1 - 1} - \sum _ {j=1}^\infty \alpha _ 1^{-j} e _ {t+j}$ (Brockwell and Davis (1991, Example 3.1.2)), which violates causality because $Y _ t$ depends on future shocks $(e _ {t+1}, e _ {t+2}, \dots)$ so $\mathop{\mathrm{cov}}\nolimits(Y _ {t-1}, e _ t) = -\alpha _ 1^{-1}\sigma^2 \ne 0$!

**Note.** Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 790-796, 897-903; manuscript p. 466-469.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Theorem 14.20

**Depends on:** hansen_2022_probabilitystatistics :: Theorem A.3

**Regime.** deterministic scalar geometric series with &#124;beta&#124; < 1

**Delivers.** absolute convergence and sum identity sum\_{k=0}^infty beta^k = 1/(1 - beta)

**Statement.**
**Theorem 14.20** $\sum _ {k=0}^{\infty} \beta^{k}=\frac{1}{1-\beta}$ is absolutely convergent if ${\vert\beta\vert\lt1}$.

**Proof.**
The series converges by the ratio test (see Theorem A.3 of *Probability and Statistics for Economists*). To find the limit,

$$
    A=\sum _ {k=0}^{\infty} \beta^{k}=1+\sum _ {k=1}^{\infty} \beta^{k}=1+\beta \sum _ {k=0}^{\infty} \beta^{k}=1+\beta A .
$$

Solving, we find $A=1 /(1-\beta)$.

**Note (addendum).** Mathematical completion (concerns the AR(1) representation of `Theorem 14.21`; the book proof of Theorem 14.20 is complete): Make the exact hypotheses needed for the printed back-substitution limit $\alpha _ 1^{N+1}Y _ {t-(N+1)} \to 0$ explicit for Lean 4 formalization. By exact algebraic induction on $N \ge 0$, ANY sequence $(Y _ t) _ {t \in ℤ}$ satisfying (14.25) $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$ satisfies the finite identity $Y _ t = \alpha _ 0 \sum _ {k=0}^N \alpha _ 1^k + \sum _ {k=0}^N \alpha _ 1^k e _ {t-k} + \alpha _ 1^{N+1}Y _ {t-(N+1)}$. To conclude (14.27) $Y _ t = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$ under $\vert\alpha _ 1\vert \lt 1$, TWO hypotheses are implicitly used on p. 467: (1) Convergence of $\sum _ {k=0}^N \alpha _ 1^k e _ {t-k}$, which holds $ℙ$-a.s. and in $L^1$ when $(e _ t)$ is strictly stationary with $𝔼\vert e _ t\vert \lt \infty$ (`Theorem 14.3`, since $\sum _ {k=0}^\infty \vert\alpha _ 1\vert^k = (1 - \vert\alpha _ 1\vert)^{-1} \lt \infty$), or in $L^2$ when $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition (14.21 infinite-order moving average process)`). (2) Vanishing of the remainder $\alpha _ 1^{N+1}Y _ {t-(N+1)} \to 0$ as $N \to \infty$, which requires strict stationarity of $(Y _ t) _ {t \in ℤ}$ (giving $ℙ(\vert\alpha _ 1^{N+1}Y _ {t-N-1}\vert \gt \epsilon) = ℙ(\vert Y _ 0\vert \gt \epsilon \vert\alpha _ 1\vert^{-N-1}) \to 0$ in probability without any moment condition on $Y _ 0$, so $Y _ t$ equals (14.27) $ℙ$-a.s. once $\sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$ converges!) or uniform $L^1$-boundedness $\sup _ {s \le t} 𝔼\vert Y _ s\vert \lt \infty$ (giving $𝔼\vert\alpha _ 1^{N+1}Y _ {t-N-1}\vert \le \vert\alpha _ 1\vert^{N+1}\sup _ {s \le t}𝔼\vert Y _ s\vert \to 0$ in $L^1$ and $ℙ$-a.s. since $\sum _ {N=0}^\infty \vert\alpha _ 1\vert^{N+1}𝔼\vert Y _ {t-N-1}\vert \lt \infty$). Without stationarity or backward growth control on $Y _ {t-k}$, the representation (14.27) fails: for $\alpha _ 1 = 1/2$ and $e _ t \equiv 0$, $\alpha _ 0 = 0$, the deterministic path $Y _ t = 2^{-t}$ satisfies $Y _ t = \frac{1}{2}Y _ {t-1}$ for all $t \in ℤ$, yet $\alpha _ 1^{N+1}Y _ {t-N-1} = 2^{-t} \not\to 0$ and $Y _ t = 2^{-t} \ne 0$!

**Note.** Proved immediately after the theorem box in Section 14.22. Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 827-827; proof lines 829-835; manuscript p. 467.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/GeometricSeries.lean#L10-L17)

---

### Theorem 14.21

**Depends on:** Definition 14.2, Definition 14.3, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity), Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.3, Theorem 14.5, Theorem 14.6, Theorem 14.20

**Regime.** AR(1) process (14.25) with strictly stationary and ergodic white noise e_t, E&#124;e_t&#124; < infty, and &#124;alpha_1&#124; < 1

**Delivers.** convergent MA(infty) representation Y_t = mu + sum\_{j=0}^infty alpha_1^j e\_{t-j} with mu = alpha_0/(1 - alpha_1), plus strict stationarity and ergodicity

**Statement.**
**Theorem 14.21** If $𝔼\left\vert e _ {t}\right\vert\lt\infty$ and $\left\vert\alpha _ {1}\right\vert\lt1$ then the AR(1) process (14.25) has the convergent representation

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \alpha _ {1}^{j} e _ {t-j} \qquad (14.27)
$$

where $\mu=\alpha _ {0} /\left(1-\alpha _ {1}\right)$. The AR(1) process $Y _ {t}$ is strictly stationary and ergodic.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

$$
    \left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right) Y _ {t}=\alpha _ {0}+e _ {t} . \qquad (14.28)
$$

**Proof.**
Our first goal is to obtain conditions under which (14.25) is stationary. We can do so by showing that $Y _ {t}$ can be written as a convergent linear process and then appealing to Theorem 14.5. To find a linear process representation for $Y _ {t}$ we can use backward recursion. Notice that $Y _ {t}$ in (14.25) depends on its previous value $Y _ {t-1}$. If we take (14.25) and lag it one period we find $Y _ {t-1}=\alpha _ {0}+\alpha _ {1} Y _ {t-2}+e _ {t-1}$. Substituting this into (14.25) we find

$$
    \begin{aligned}
    Y _ {t} & =\alpha _ {0}+\alpha _ {1}\left(\alpha _ {0}+\alpha _ {1} Y _ {t-2}+e _ {t-1}\right)+e _ {t} \cr
    & =\alpha _ {0}+\alpha _ {1} \alpha _ {0}+\alpha _ {1}^{2} Y _ {t-2}+\alpha _ {1} e _ {t-1}+e _ {t} .
    \end{aligned}
$$

Similarly we can lag (14.31) twice to find $Y _ {t-2}=\alpha _ {0}+\alpha _ {1} Y _ {t-3}+e _ {t-2}$ and can be used to substitute out $Y _ {t-2}$. Continuing recursively $t$ times, we find

$$
    \begin{aligned}
    Y _ {t} & =\alpha _ {0}\left(1+\alpha _ {1}+\alpha _ {1}^{2}+\cdots+\alpha _ {1}^{t-1}\right)+\alpha _ {1}^{t} Y _ {0}+\alpha _ {1}^{t-1} e _ {1}+\alpha _ {1}^{t-2} e _ {2}+\cdots+e _ {t} \cr
    & =\alpha _ {0} \sum _ {j=0}^{t-1} \alpha _ {1}^{j}+\alpha _ {1}^{t} Y _ {0}+\sum _ {j=0}^{t-1} \alpha _ {1}^{j} e _ {t-j} . \qquad (14.26)
    \end{aligned}
$$

Thus $Y _ {t}$ equals an intercept plus the scaled initial condition $\alpha _ {1}^{t} Y _ {0}$ and the moving average $\sum _ {j=0}^{t-1} \alpha _ {1}^{j} e _ {t-j}$.

Now suppose we continue this recursion into the infinite past. By Theorem 14.3 this converges if $\sum _ {j=0}^{\infty}\left\vert\alpha _ {1}\right\vert^{j}\lt\infty$. The limit is provided by the following well-known result.

Thus the intercept in (14.26) converges to $\alpha _ {0} /\left(1-\alpha _ {1}\right)$. We deduce the following:

This suggests an alternative way of obtaining the representation (14.27). We can invert the operator $\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)$ to write $Y _ {t}$ as a function of lagged $e _ {t}$. That is, suppose that the inverse operator $\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}$ exists. Then we can use this operator on (14.28) to find

$$
    Y _ {t}=\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right) Y _ {t}=\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}\left(\alpha _ {0}+e _ {t}\right) . \qquad (14.29)
$$

What is the operator $\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}$ ? Recall from Theorem 14.20 that for $\vert x\vert\lt1$,

$$
    \sum _ {j=0}^{\infty} x^{j}=\frac{1}{1-x}=(1-x)^{-1} .
$$

Evaluate this expression at $x=\alpha _ {1} z$. We find

$$
    \left(1-\alpha _ {1} z\right)^{-1}=\sum _ {j=0}^{\infty} \alpha _ {1}^{j} z^{j} . \qquad (14.30)
$$

Setting $z=\mathrm{L}$ this is

$$
    \left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}=\sum _ {j=0}^{\infty} \alpha _ {1}^{j} \mathrm{\nobreakspace L}^{j} .
$$

Substituted into (14.29) we obtain

$$
    \begin{aligned}
    Y _ {t} & =\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}\left(\alpha _ {0}+e _ {t}\right) \cr
    & =\left(\sum _ {j=0}^{\infty} \alpha^{j} \mathrm{\nobreakspace L}^{j}\right)\left(\alpha _ {0}+e _ {t}\right) \cr
    & =\sum _ {j=0}^{\infty} \alpha _ {1}^{j} \mathrm{\nobreakspace L}^{j}\left(\alpha _ {0}+e _ {t}\right) \cr
    & =\sum _ {j=0}^{\infty} \alpha _ {1}^{j}\left(\alpha _ {0}+e _ {t-j}\right) \cr
    & =\frac{\alpha _ {0}}{1-\alpha _ {1}}+\sum _ {j=0}^{\infty} \alpha _ {1}^{j} e _ {t-j}
    \end{aligned}
$$

which is (14.27). This is valid for $\left\vert\alpha _ {1}\right\vert\lt1$.

**Note (printed slip).** In the backward-recursion derivation, 'Similarly we can lag (14.31) twice' misnumbers the AR(1) equation; read '(14.25)'.

**Note (printed slip).** In the lag-operator derivation following (14.30), the second line of the aligned display prints $\alpha^{j} \mathrm{L}^{j}$ without the subscript; read $\alpha _ {1}^{j} \mathrm{L}^{j}$.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.21): Assume $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\vert e _ t\vert \lt \infty$, and $\vert\alpha _ 1\vert \lt 1$ (Brockwell and Davis (1991, Theorem 3.1.1)). (1) *Existence, strict stationarity, and ergodicity*: Because $\vert\alpha _ 1\vert \lt 1$, the geometric weights $a _ k := \alpha _ 1^k$ satisfy $\sum _ {k=0}^\infty \vert a _ k\vert = \frac{1}{1 - \vert\alpha _ 1\vert} \lt \infty$. By `Theorem 14.6`, the series $U _ t := \sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$ converges absolutely on a single shift-invariant full-measure event $\Omega^\ast = \bigcap _ {t \in ℤ}\lbrace\sum _ {k=0}^\infty \vert\alpha _ 1\vert^k \vert e _ {t-k}\vert \lt \infty\rbrace$ ($ℙ(\Omega^\ast) = 1$) and in $L^1(\Omega, ℱ, ℙ)$, and $(U _ t) _ {t \in ℤ}$ is strictly stationary and ergodic. Adding the constant $\mu := \frac{\alpha _ 0}{1 - \alpha _ 1}$ via the measurable bijection $u \mapsto \mu + u$ (`Theorem 14.5`) shows $Y _ t := \mu + U _ t$ is strictly stationary and ergodic. Moreover, on $\Omega^\ast$, $\alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t = \alpha _ 0 + \frac{\alpha _ 1\alpha _ 0}{1 - \alpha _ 1} + e _ t + \sum _ {k=0}^\infty \alpha _ 1^{k+1}e _ {t-1-k} = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {j=0}^\infty \alpha _ 1^j e _ {t-j} = Y _ t$, confirming $Y _ t$ solves (14.25) $ℙ$-a.s. for all $t \in ℤ$. (2) *Uniqueness in the class of strictly stationary processes*: Suppose $(\widetilde{Y} _ t) _ {t \in ℤ}$ is ANY strictly stationary process solving $\widetilde{Y} _ t = \alpha _ 0 + \alpha _ 1 \widetilde{Y} _ {t-1} + e _ t$ $ℙ$-a.s. for all $t \in ℤ$ (even without assuming $𝔼\vert\widetilde{Y} _ t\vert \lt \infty$ or joint stationarity of $(\widetilde{Y} _ t, Y _ t){}$). Setting $D _ t := \widetilde{Y} _ t - Y _ t$, marginal stationarity $\widetilde{Y} _ {t-N-1} \stackrel{d}{=} \widetilde{Y} _ 0$ and $Y _ {t-N-1} \stackrel{d}{=} Y _ 0$ implies $\vert D _ {t-N-1}\vert \le \vert\widetilde{Y} _ {t-N-1}\vert + \vert Y _ {t-N-1}\vert = O _ p(1)$ as $N \to \infty$, while $D _ t = \alpha _ 1 D _ {t-1} = \cdots = \alpha _ 1^{N+1}D _ {t-N-1}$ $ℙ$-a.s. for every $N \ge 0$; since $\vert\alpha _ 1\vert^{N+1} \to 0$, $\alpha _ 1^{N+1}D _ {t-N-1} \xrightarrow{p} 0$, forcing $D _ t = 0$ $ℙ$-a.s. for each $t \in ℤ$ and hence $ℙ(\forall t \in ℤ,\thinspace \widetilde{Y} _ t = Y _ t) = 1$! At the unit-root boundary $\vert\alpha _ 1\vert = 1$ with i.i.d. non-degenerate $e _ t$ (or $\alpha _ 0 \ne 0$ when $\alpha _ 1 = 1$), NO strictly stationary solution exists at all: if $Y _ t = Y _ {t-1} + \alpha _ 0 + e _ t$ were strictly stationary, iterating $n$ times would give $Y _ n - Y _ 0 = n\alpha _ 0 + \sum _ {t=1}^n e _ t$, where the left-hand side is tight ($O _ p(1){}$) as $n \to \infty$ while $\vert 𝔼[e^{is(n\alpha _ 0 + \sum _ {t=1}^n e _ t)}]\vert = \vert\varphi _ e(s)\vert^n \to 0$ for small $s \ne 0$, contradicting tightness by Lévy's continuity theorem (for $\alpha _ 1 = -1$, apply the same argument to $W _ t := (-1)^t(Y _ t - \alpha _ 0/2)$, which satisfies $W _ t = W _ {t-1} + (-1)^t e _ t$ and $\vert W _ t\vert = \vert Y _ t - \alpha _ 0/2\vert$, so $W _ n - W _ 0 = \sum _ {t=1}^n (-1)^t e _ t$ has characteristic function of modulus $\vert\varphi _ e(s)\vert^n$)!

**Note.** Derived in Section 14.22 first by backward recursion prior to Theorem 14.20 and then alternatively by inverting the lag-operator polynomial (1 - alpha_1 L) in (14.28)-(14.30). Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 839-845; proof lines 805-825, 837-837, 905-941; manuscript p. 468.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Autoregression.lean#L103-L150)

---

### Result (14.22 AR(1) moments and autocorrelations)

**Depends on:** Definition 14.1, Definition (14.4 autocorrelations), Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.20, Theorem 14.21

**Regime.** stationary AR(1) process (14.25) with &#124;alpha_1&#124; < 1 and white noise e_t of variance sigma^2

**Delivers.** closed-form mean mu = alpha_0/(1 - alpha_1), variance sigma^2/(1 - alpha_1^2), autocovariances gamma(k) = alpha_1^k var[Y_t], and autocorrelations rho(k) = alpha_1^k

**Statement.**
We can compute the moments of $Y _ {t}$ from (14.27)

$$
    \begin{gathered}
    𝔼\left[Y _ {t}\right]=\mu+\sum _ {k=0}^{\infty} \alpha _ {1}^{k} 𝔼\left[e _ {t-k}\right]=\mu \cr
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\sum _ {k=0}^{\infty} \alpha _ {1}^{2 k} \mathop{\mathrm{var}}\nolimits\left[e _ {t-k}\right]=\frac{\sigma^{2}}{1-\alpha _ {1}^{2}} .
    \end{gathered}
$$

$$
    \begin{aligned}
    & \gamma(k)=\alpha _ {1}^{k} \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] \cr
    & \rho(k)=\alpha _ {1}^{k} .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \alpha _ {1}^{j} e _ {t-j} \qquad (14.27)
$$

**Proof.**
One way to calculate the moments is as follows. Apply expectations to both sides of (14.25)

$$
    𝔼\left[Y _ {t}\right]=\alpha _ {0}+\alpha _ {1} 𝔼\left[Y _ {t-1}\right]+𝔼\left[e _ {t}\right]=\alpha _ {0}+\alpha _ {1} 𝔼\left[Y _ {t-1}\right] .
$$

Stationarity implies $𝔼\left[Y _ {t-1}\right]=𝔼\left[Y _ {t}\right]$. Solving we find $𝔼\left[Y _ {t}\right]=\alpha _ {0} /\left(1-\alpha _ {1}\right)$. Similarly,

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\mathop{\mathrm{var}}\nolimits\left[\alpha Y _ {t-1}+e _ {t}\right]=\alpha _ {1}^{2} \mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]+\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\alpha _ {1}^{2} \mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]+\sigma^{2} .
$$

Stationarity implies $\mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]=\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]$. Solving we find $\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\sigma^{2} /\left(1-\alpha _ {1}^{2}\right)$. This method is useful for calculation of autocovariances and autocorrelations. For simplicity set $\alpha _ {0}=0$ so that $𝔼\left[Y _ {t}\right]=0$ and $𝔼\left[Y _ {t}^{2}\right]=\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]$. We find

$$
    \gamma(1)=𝔼\left[Y _ {t-1} Y _ {t}\right]=𝔼\left[Y _ {t-1}\left(\alpha _ {1} Y _ {t-1}+e _ {t}\right)\right]=\alpha _ {1} \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]
$$

so

$$
    \rho(1)=\gamma(1) / \mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=\alpha _ {1} .
$$

Furthermore,

$$
    \gamma(k)=𝔼\left[Y _ {t-k} Y _ {t}\right]=𝔼\left[Y _ {t-k}\left(\alpha _ {1} Y _ {t-1}+e _ {t}\right)\right]=\alpha _ {1} \gamma(k-1) .
$$

By recursion we obtain

**Note (printed slip).** The variance derivation prints $\mathop{\mathrm{var}}\nolimits[\alpha Y _ {t-1} + e _ {t}]$ without the subscript on $\alpha$; read $\mathop{\mathrm{var}}\nolimits[\alpha _ {1} Y _ {t-1} + e _ {t}]$.

**Note (addendum).** Mathematical completion: Assume $\vert\alpha _ 1\vert \lt 1$ and $e _ t \sim \mathrm{WN}(0, \sigma^2)$ (`Definition 14.6`), and let $Y _ t = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {j=0}^\infty \alpha _ 1^j e _ {t-j}$ be the unique covariance-stationary solution of $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$. Since $\sum _ {j=0}^\infty (\alpha _ 1^j)^2 = \sum _ {j=0}^\infty (\alpha _ 1^2)^j = \frac{1}{1 - \alpha _ 1^2} \lt \infty$ and $\sum _ {j=0}^\infty \vert\alpha _ 1\vert^j = \frac{1}{1 - \vert\alpha _ 1\vert} \lt \infty$, applying `Result (14.21 moments of infinite-order moving average process)` with $\mu = \frac{\alpha _ 0}{1 - \alpha _ 1}$ and $\theta _ j = \alpha _ 1^j$ immediately yields: (1) $𝔼[Y _ t] = \frac{\alpha _ 0}{1 - \alpha _ 1}$; (2) $\mathop{\mathrm{var}}\nolimits[Y _ t] = \gamma(0) = \sigma^2 \sum _ {j=0}^\infty \alpha _ 1^{2j} = \frac{\sigma^2}{1 - \alpha _ 1^2}$; (3) for every $k \ge 0$, $\gamma(k) = \sigma^2 \sum _ {j=0}^\infty \alpha _ 1^{j+k}\alpha _ 1^j = \alpha _ 1^k \sigma^2 \sum _ {j=0}^\infty \alpha _ 1^{2j} = \frac{\sigma^2 \alpha _ 1^k}{1 - \alpha _ 1^2} = \alpha _ 1^k \gamma(0)$ (and $\gamma(-k) = \alpha _ 1^{\vert k\vert}\gamma(0)$ for $k \lt 0$); (4) assuming additionally $\sigma^2 \gt 0$ so $\gamma(0) \gt 0$, $\rho(k) = \gamma(k)/\gamma(0) = \alpha _ 1^{\vert k\vert}$ for all $k \in ℤ$, and the long-run variance is $\Omega = \sum _ {k=-\infty}^\infty \gamma(k) = \sigma^2 \big(\sum _ {j=0}^\infty \alpha _ 1^j\big)^2 = \frac{\sigma^2}{(1 - \alpha _ 1)^2}$. Note also the Yule-Walker shortcut: since $Y _ {t-k} - \mu = \sum _ {j=0}^\infty \alpha _ 1^j e _ {t-k-j} \perp e _ t$ for all $k \ge 1$, multiplying $(Y _ t - \mu) = \alpha _ 1(Y _ {t-1} - \mu) + e _ t$ by $Y _ {t-k} - \mu$ and taking expectations gives $\gamma(k) = \alpha _ 1 \gamma(k - 1)$ for $k \ge 1$ and $\gamma(0) = \alpha _ 1^2 \gamma(0) + \sigma^2$.

**Note.** Derived directly in Section 14.22 by taking expectations, variances, and recursive covariances of (14.25). Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 847-854, 888-893; proof lines 856-886; manuscript p. 468-469.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/InfiniteMovingAverage.lean#L278-L323)

---

### Definition (14.22 invertible lag polynomial)

**Depends on:** Definition 14.7

**Statement.**
This illustrates another important concept. We say that a polynomial $\alpha(z)$ is **invertible** if

$$
    \alpha(z)^{-1}=\sum _ {j=0}^{\infty} a _ {j} z^{j}
$$

is absolutely convergent. In particular, the AR(1) autoregressive polynomial $\alpha(z)=1-\alpha _ {1} z$ is invertible if $\left\vert\alpha _ {1}\right\vert\lt1$. This is the same condition as for stationarity of the AR(1) process. Invertibility turns out to be a useful property.

**Note (addendum).** Mathematical completion: Under $\vert\alpha _ 1\vert \lt 1$, $(1 - \alpha _ 1 z)^{-1} = \sum _ {j=0}^\infty \alpha _ 1^j z^j$ converges absolutely in the Wiener algebra $𝒲 _ 0$ (`Theorem 14.19`) for all $\vert z\vert \le 1$. On the space of covariance-stationary $L^2$ processes (or strictly stationary $L^1$ processes, `Theorem 14.3`), the bounded linear operator $B := \sum _ {j=0}^\infty \alpha _ 1^j \mathrm{L}^j$ satisfies the exact two-sided operator inverse identity $B(1 - \alpha _ 1 \mathrm{L})Z _ t = \lim _ {N \to \infty} \sum _ {j=0}^N \alpha _ 1^j (Z _ {t-j} - \alpha _ 1 Z _ {t-j-1}) = Z _ t - \lim _ {N \to \infty} \alpha _ 1^{N+1}Z _ {t-N-1} = Z _ t$ and $(1 - \alpha _ 1 \mathrm{L})BZ _ t = Z _ t$ in $L^2$ (respectively $L^1$ and $ℙ$-a.s.), with constants transforming as $(1 - \alpha _ 1 \mathrm{L})^{-1}\alpha _ 0 = \big(\sum _ {j=0}^\infty \alpha _ 1^j\big)\alpha _ 0 = \frac{\alpha _ 0}{1 - \alpha _ 1}$.

**Note.** Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 943-949; manuscript p. 469.

---

### Definition (14.23 random walk and explosive AR(1) processes)

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial)

**Statement.**
If $\alpha _ {0}=0$ and $\alpha _ {1}=1$ the model is known as a **random walk**.

$$
    Y _ {t}=Y _ {t-1}+e _ {t} .
$$

This is also called a **unit root process**, a **martingale**, or an **integrated process**. By back-substitution

$$
    Y _ {t}=Y _ {0}+\sum _ {j=1}^{t} e _ {j} .
$$

Thus the initial condition does not disappear for large $t$. Consequently the series is non-stationary. The autoregressive polynomial $\alpha(z)=1-z$ is not invertible, meaning that $Y _ {t}$ cannot be written as a convergent function of the infinite past history of $e _ {t}$.

If $\alpha _ {1}\gt1$ the process is **explosive**. The model (14.25) with $\alpha _ {1}\gt1$ exhibits exponential growth and high sensitivity to initial conditions. Explosive autoregressive processes do not seem to be good descriptions for most economic time series. While aggregate time series such as the GDP process displayed in Figure 14.1(a) exhibit a similar exponential growth pattern, the exponential growth can typically be removed by taking logarithms.

The case $\alpha _ {1}\lt-1$ induces explosive oscillating growth and does not appear to be empirically relevant for economic applications.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

**Note (addendum).** Mathematical completion: Initialized at $t = 0$ with a random variable $Y _ 0$ on $(\Omega, ℱ, ℙ)$, induction on $t \ge 1$ yields: (1) for the random walk with drift (14.30), $Y _ t = Y _ 0 + \alpha _ 0 t + \sum _ {j=1}^t e _ j$, so if $𝔼[Y _ 0^2] \lt \infty$, $e _ t \sim \mathrm{WN}(0, \sigma^2)$ with $\sigma^2 \gt 0$, and $\mathop{\mathrm{cov}}\nolimits(Y _ 0, e _ j) = 0$ for $j \ge 1$, then $𝔼[Y _ t] = 𝔼[Y _ 0] + \alpha _ 0 t$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = \mathop{\mathrm{var}}\nolimits[Y _ 0] + t\sigma^2 \to \infty$, and for $1 \le s \le t$, $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ s) = \mathop{\mathrm{var}}\nolimits[Y _ 0] + s\sigma^2$ (giving sample-path persistence $\mathop{\mathrm{corr}}\nolimits(Y _ t, Y _ s) = \sqrt{s/t} \to 1$ as $t \to \infty$ with $t - s = k$ fixed, yet non-stationarity because $\mathop{\mathrm{var}}\nolimits[Y _ t]$ depends linearly on $t$); (2) for the explosive $\mathop{\mathrm{AR}}\nolimits(1)$ ($\vert\alpha _ 1\vert \gt 1$ with $\alpha _ 0 = 0$), unrolling forward from $Y _ 0$ gives $Y _ t = \alpha _ 1^t Y _ 0 + \sum _ {j=0}^{t-1} \alpha _ 1^j e _ {t-j} = \alpha _ 1^t \big(Y _ 0 + \sum _ {m=1}^t \alpha _ 1^{-m}e _ m\big)$, whose variance $\alpha _ 1^{2t}\mathop{\mathrm{var}}\nolimits[Y _ 0] + \sigma^2 \frac{\alpha _ 1^{2t} - 1}{\alpha _ 1^2 - 1}$ grows exponentially at rate $\alpha _ 1^{2t} \to \infty$ (with $\alpha _ 1^{-t}Y _ t \overset{L^2, \text{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Y _ 0 + \sum _ {m=1}^\infty \alpha _ 1^{-m}e _ m$, explaining why explosive OLS converges at super-fast rate $\alpha _ 1^n$ to a Cauchy/non-Gaussian limit when $e _ t \sim \mathrm{N}(0, \sigma^2)$, White (1958)).

**Note.** Section 14.23 Unit Root and Explosive AR(1) Processes. Source passage: Ch_14/Ch_14.md, lines 955-967, 976-978; manuscript p. 470-471.

**Note (references).** (1) White, John S. (1958): “The limiting distribution of the serial correlation coefficient in the explosive case,” *The Annals of Mathematical Statistics*, 29, 1188-1197. · [DOI 10.1214/aoms/1177706450](https://doi.org/10.1214/aoms/1177706450)

---

### Definition (14.24 AR(2) process and companion VAR(1) form)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity)

**Statement.**
The **second-order autoregressive process**, denoted **AR(2)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+e _ {t} \qquad (14.31)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process. The dynamic patterns of an AR(2) process are more complicated than an AR(1) process.

Using the lag operator we can write (14.31) as

$$
    Y _ {t}-\alpha _ {1} \mathrm{\nobreakspace L} Y _ {t}-\alpha _ {2} \mathrm{\nobreakspace L}^{2} Y _ {t}=\alpha _ {0}+e _ {t},
$$

or $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+e _ {t}$ where $\alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}$. We call $\alpha(z)$ the **autoregressive polynomial** of $Y _ {t}$.

We would like to find the conditions for the stationarity of $Y _ {t}$. It turns out that it is convenient to transform the process (14.31) into a VAR(1) process (to be studied in the next chapter). Set $\widetilde{Y} _ {t}=\left(Y _ {t}, Y _ {t-1}\right)^{\prime}$, which is stationary if and only if $Y _ {t}$ is stationary. Equation (14.31) implies that $\widetilde{Y} _ {t}$ satisfies

$$
    \binom{Y _ {t}}{Y _ {t-1}}=\left(\begin{array}{cc}
    \alpha _ {1} & \alpha _ {2} \cr
    1 & 0
    \end{array}\right)\binom{Y _ {t-1}}{Y _ {t-2}}+\binom{a _ {0}+e _ {t}}{0}
$$

or

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

where

$$
    𝑨=\left(\begin{array}{cc}\alpha _ {1} & \alpha _ {2} \cr 1 & 0\end{array}\right)
$$

and $\widetilde{e} _ {t}=\left(a _ {0}+e _ {t}, 0\right)^{\prime}$.

**Note (printed slip).** The companion VAR(1) display and the inline definition of $\widetilde{e} _ {t}$ print Latin italic $a _ {0}$ in $(a _ {0}+e _ {t}, 0)^{\prime}$; read $\alpha _ {0}$, the intercept of (14.31).

**Note (addendum).** Mathematical completion: The scalar $\mathop{\mathrm{AR}}\nolimits(2)$ equation $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + \alpha _ 2 Y _ {t-2} + e _ t$ is algebraically equivalent to the 2-dimensional companion $\mathop{\mathrm{VAR}}\nolimits(1)$ system $\widetilde{Y} _ t = \widetilde{a} + 𝑨\widetilde{Y} _ {t-1} + \widetilde{e} _ t$ for $\widetilde{Y} _ t = (Y _ t, Y _ {t-1})'$, $\widetilde{a} = (\alpha _ 0, 0)'$, $\widetilde{e} _ t = (e _ t, 0)'$, and

$$
    𝑨 = \begin{pmatrix} \alpha _ 1 & \alpha _ 2 \cr 1 & 0 \end{pmatrix}
$$

because the first row reproduces $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + \alpha _ 2 Y _ {t-2} + e _ t$ and the second row is the tautology $Y _ {t-1} = Y _ {t-1}$. Expanding

$$
    \det(\lambda 𝑰 _ 2 - 𝑨) = \det\begin{pmatrix} \lambda - \alpha _ 1 & -\alpha _ 2 \cr -1 & \lambda \end{pmatrix} = \lambda^2 - \alpha _ 1\lambda - \alpha _ 2
$$

and $\det(𝑰 _ 2 - 𝑨z) = 1 - \alpha _ 1 z - \alpha _ 2 z^2 = \alpha(z)$ confirms that for ${\lambda \ne 0}$, $\lambda$ is an eigenvalue of $𝑨$ iff $z = \lambda^{-1}$ is a root of $\alpha(z) = 0$ (and when $\alpha _ 2 = 0$, $𝑨$ has eigenvalues $\lbrace\alpha _ 1, 0\rbrace$ while $\alpha(z) = 1 - \alpha _ 1 z$ has degree ${1}$).

**Note.** Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 982-988, 998-1004, 1006-1021; manuscript p. 471.

---

[Previous part](part_04.md) · [Next part](part_06.md)
