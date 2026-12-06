[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.3

**Depends on:** Definition 14.2, Definition 14.3, Definition (14.6 infinite-order moving average transformation), Theorem 14.2, hansen_2022_probabilitystatistics :: Theorem A.2, Result (Markov's Inequality (standard form) B.36), Result (Triangle Inequality B.1)

**Regime.** strictly stationary scalar Y_t with E&#124;Y&#124; < infty; absolutely summable coefficients sum\_{j=0}^infty &#124;a_j&#124; < infty

**Delivers.** almost sure convergence and strict stationarity of X_t = sum\_{j=0}^infty a_j Y\_{t-j}

**Statement.**
**Theorem 14.3** If $Y _ {t}$ is strictly stationary, $𝔼\vert Y\vert\lt\infty$, and $\sum _ {j=0}^{\infty}\left\vert a _ {j}\right\vert\lt\infty$, then (14.3) converges almost surely. Furthermore, $X _ {t}$ is strictly stationary.

**Referenced equations:**

$$
    X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j} . \qquad (14.3)
$$

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

**Proof.**
By the Cauchy criterion for convergence (see Theorem A.2 of *Probability and Statistics for Economists*), $S _ {N}=\sum _ {j=0}^{N} a _ {j} Y _ {t-j}$ converges almost surely if for all ${\epsilon\gt0}$,

$$
    \inf _ {N} \sup _ {j\gt N}\left\vert S _ {N+j}-S _ {N}\right\vert \leq \epsilon .
$$

Let $A _ {\epsilon}$ be this event. Its complement is

$$
    A _ {\epsilon}^{c}=\bigcap _ {N=1}^{\infty}\left\lbrace\sup _ {j\gt N}\left\vert\sum _ {i=N+1}^{N+j} a _ {i} Y _ {t-i}\right\vert\gt\epsilon\right\rbrace .
$$

This has probability

$$
    ℙ\left[A _ {\epsilon}^{c}\right] \leq \lim _ {N \rightarrow \infty} ℙ\left[\sup _ {j\gt N}\left\vert\sum _ {i=N+1}^{N+j} a _ {i} Y _ {t-i}\right\vert\gt\epsilon\right] \leq \lim _ {N \rightarrow \infty} \frac{1}{\epsilon} 𝔼\left[\sup _ {j\gt N}\left\vert\sum _ {i=N+1}^{N+j} a _ {i} Y _ {t-i}\right\vert\right] \leq \frac{1}{\epsilon} \lim _ {N \rightarrow \infty} \sum _ {i=N+1}^{\infty}\left\vert a _ {i}\right\vert 𝔼\left\vert Y _ {t-i}\right\vert=0 .
$$

The second equality is Markov's inequality (B.36) and the following is the triangle inequality (B.1). The limit is zero because $\sum _ {i=0}^{\infty}\left\vert a _ {i}\right\vert\lt\infty$ and $𝔼\left\vert Y _ {t}\right\vert\lt\infty$. Hence for all $\epsilon\gt0, ℙ\left[A _ {\epsilon}^{c}\right]=0$ and $ℙ\left[A _ {\epsilon}\right]=1$. This means that $S _ {N}$ converges with probability one, as claimed.

Since $Y _ {t}$ is strictly stationary then $X _ {t}$ is as well by Theorem 14.2.

**Note (addendum).** Mathematical completion: Two clarifications tighten the printed proof into a complete Lean-4 argument (see also Brockwell and Davis (1991, Proposition 3.1.1)). First, in the printed Cauchy-criterion calculation on p. 499, the difference between partial sums at $N$ and $N + m$ ($m \ge 1$) is $S _ {t,N+m} - S _ {t,N} = \sum _ {j=N+1}^{N+m} a _ j Y _ {t-j}$. By Tonelli's theorem for nonnegative measurable series and strict stationarity ($𝔼\vert Y _ {t-j}\vert = 𝔼\vert Y _ 0\vert =: C \lt \infty$), $𝔼\big[\sum _ {j=0}^\infty \vert a _ j\vert\vert Y _ {t-j}\vert\big] = \sum _ {j=0}^\infty \vert a _ j\vert 𝔼\vert Y _ {t-j}\vert = C\sum _ {j=0}^\infty \vert a _ j\vert \lt \infty$. Hence for each $t \in ℤ$, the event $\Omega _ t := \lbrace\omega \in \Omega : \sum _ {j=0}^\infty \vert a _ j\vert\vert Y _ {t-j}(\omega)\vert \lt \infty\rbrace$ has $ℙ(\Omega _ t) = 1$, and on $\Omega _ t$ the partial sums $S _ {t,N}(\omega)$ converge absolutely in $ℝ$ (`Definition 14.3`) to a limit $X _ t(\omega)$ while also converging in $L^1(\Omega, ℱ, ℙ)$ since $𝔼\vert X _ t - S _ {t,N}\vert \le C\sum _ {j=N+1}^\infty \vert a _ j\vert \to 0$. Second, to apply `Theorem 14.2` across all $t \in ℤ$ simultaneously with a *single* deterministic Borel-measurable function $\phi : ℝ^{ℕ _ 0} \to ℝ$, set $D := \lbrace u = (u _ 0, u _ 1, \dots) \in ℝ^{ℕ _ 0} : \sum _ {j=0}^\infty \vert a _ j\vert\vert u _ j\vert \lt \infty\rbrace \in ℬ(ℝ)^{\otimes ℕ _ 0}$ and define $\phi(u) := \lim _ {N \to \infty} \sum _ {j=0}^N a _ j u _ j$ for $u \in D$ and $\phi(u) := 0$ for $u \notin D$; $\phi$ is Borel measurable as the pointwise limit of measurable functions $\mathbb{1} _ D(u)\sum _ {j=0}^N a _ j u _ j$, and on the countable intersection $\Omega^\ast := \bigcap _ {t \in ℤ} \Omega _ t$ (which satisfies $ℙ(\Omega^\ast) = 1$ by countable subadditivity), $X _ t(\omega) = \phi(Y _ t(\omega), Y _ {t-1}(\omega), \dots)$ holds for all $t \in ℤ$, so `Theorem 14.2` yields strict stationarity of $(X _ t) _ {t \in ℤ}$. Both hypotheses are sharp: if $Y _ t \ge 0$ are i.i.d. with $ℙ(Y _ 0 \gt y) = (\log(e + y))^{-1}$ ($𝔼\vert Y _ 0\vert = \infty$) and $a _ j = (j + 1)^{-2}$ ($\sum _ {j=0}^\infty \vert a _ j\vert = \pi^2/6 \lt \infty$), then $\sum _ {j=1}^\infty ℙ(a _ j Y _ {t-j} \gt 1) \ge \sum _ {j=2}^\infty (3\log(j + 1))^{-1} = \infty$, so $\sum _ {j=0}^\infty a _ j Y _ {t-j}$ diverges $ℙ$-a.s. by the second Borel-Cantelli lemma; conversely, if $Y _ t$ are i.i.d. Rademacher (${\pm 1}$, $𝔼\vert Y _ 0\vert = 1 \lt \infty$) and $a _ j \equiv 1$, then $\sum _ {j=0}^\infty \vert a _ j\vert = \infty$ and $S _ {t,N}$ diverges everywhere.

**Note.** Section 14.6 Convergent Series. Source passage: Ch_14/Ch_14.md, lines 182-182; proof lines 2194-2214; manuscript p. 450.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L180-L196)
