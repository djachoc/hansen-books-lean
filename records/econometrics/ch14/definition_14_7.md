[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition 14.7

**Depends on:** none

**Statement.**
**Definition 14.7** The **lag operator** L satisfies $\mathrm{L} Y _ {t}=Y _ {t-1}$.

**Note (addendum).** Mathematical completion: For a covariance-stationary process $(Y _ t) _ {t \in ℤ}$ on $(\Omega, ℱ, ℙ)$, the lag (backshift) operator $\mathrm{L}$ is rigorously defined on the closed time-domain Hilbert space $ℳ _ \infty := \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ t : t \in ℤ\rbrace)$ by setting $\mathrm{L}(1) := 1$ and $\mathrm{L}(Y _ t) := Y _ {t-1}$ for all $t \in ℤ$; because $\Vert\sum _ {i=1}^k c _ i(Y _ {t _ i - 1} - \mu)\Vert _ {L^2}^2 = \sum _ {i,j=1}^k c _ i c _ j \gamma(t _ i - t _ j) = \Vert\sum _ {i=1}^k c _ i(Y _ {t _ i} - \mu)\Vert _ {L^2}^2$, $\mathrm{L}$ extends uniquely by linearity and continuity to a unitary operator on the centered space $\widetilde{ℳ} _ \infty := \lbrace Z \in ℳ _ \infty : 𝔼[Z] = 0\rbrace$ ($\Vert\mathrm{L}Z\Vert _ {L^2} = \Vert Z\Vert _ {L^2}$; Brockwell and Davis (1991, Section 4.10)). Note a crucial algebraic subtlety with constants: $\mathrm{L}c = c$ for constant $c \in ℝ$, so $b(\mathrm{L})(c + Z _ t) = b(1)c + b(\mathrm{L})Z _ t$! For an infinite series $b(\mathrm{L}) = \sum _ {k=0}^\infty b _ k \mathrm{L}^k$, operator convergence $b(\mathrm{L})Z _ t = \lim _ {N \to \infty} \sum _ {k=0}^N b _ k Z _ {t-k}$ in $L^2$ holds for EVERY covariance-stationary $Z _ t$ whenever $\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$ (since $\sum _ {k=0}^\infty \vert b _ k\vert\Vert Z _ {t-k}\Vert _ {L^2} = \Vert Z _ 0\Vert _ {L^2}\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$), and holds for weak white noise $Z _ t = e _ t \sim \mathrm{WN}(0, \sigma^2)$ under the weaker condition $\sum _ {k=0}^\infty b _ k^2 \lt \infty$.

**Note.** Higher powers satisfy L^k Y_t = Y\_{t-k}, allowing linear representations to be written compactly via lag polynomials b(L) = sum\_{j=0}^infty b_j L^j. Section 14.17 Lag Operator. Source passage: Ch_14/Ch_14.md, lines 658-658; manuscript p. 463.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
