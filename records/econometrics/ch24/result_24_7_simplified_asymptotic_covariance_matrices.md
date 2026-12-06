[Econometrics: records](../README.md) / [`ch24`](README.md)

### Result (24.7 simplified asymptotic covariance matrices)

**Depends on:** Definition (24.4 linear quantile regression model), Definition (24.7 quantile independence), Theorem 24.3, Theorem 24.4

**Regime.** inherited: Theorem 24.4; correct conditional quantile specification Q_tau[Y &#124; X] = X'beta_tau for V_tau^c, plus quantile independence f_tau(0 &#124; x) = f_tau(0) > 0 for V_tau^0

**Delivers.** simplified asymptotic covariance formulas V_tau^c = tau(1-tau) Q_tau^{-1} Q Q_tau^{-1} and V_tau^0 = (tau(1-tau)/f_tau(0)^2) Q^{-1}

**Statement.**
Combined with (24.19) we have three levels of asymptotic covariance matrices.

1. General: $𝑽 _ {\tau}=𝑸 _ {\tau}^{-1} \Omega _ {\tau} 𝑸 _ {\tau}^{-1}$
2. Correct Specification: $𝑽 _ {\tau}^{c}=\tau(1-\tau) 𝑸 _ {\tau}^{-1} 𝑸 𝑸 _ {\tau}^{-1}$
3. Quantile Independence: $𝑽 _ {\tau}^{0}=\frac{\tau(1-\tau)}{f _ {\tau}(0)^{2}} 𝑸^{-1}$

**Referenced equations:**

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

$$
    𝑸 _ {\tau}=𝔼\left[X X^{\prime}\right] f _ {\tau}(0) . \qquad (24.19)
$$

**Proof.**
The asymptotic covariance matrix in Theorem 24.4 simplifies under correct specification. If $ℚ _ {\tau}[Y \mid X]=$ $X^{\prime} \beta _ {\tau}$ then $𝔼\left[\psi _ {\tau}^{2} \mid X\right]=\tau(1-\tau)$. It follows that $\Omega _ {\tau}=\tau(1-\tau) 𝑸$ where $𝑸=𝔼\left[X X^{\prime}\right]$.

**Note (addendum).** Mathematical completion (complete derivations of $𝑽 _ {\tau}^{c}$ and $𝑽 _ {\tau}^{0}$): (1) *Correct specification (*$𝑽 _ {\tau}^{c}$): Write $e = Y - X^{\prime}\beta _ {\tau}$ and expand $\psi _ {\tau}^{2} = (\tau - \mathbb{1}\lbrace e \lt 0\rbrace)^{2} = \tau^{2} - 2\tau\mathbb{1}\lbrace e \lt 0\rbrace + \mathbb{1}\lbrace e \lt 0\rbrace = \tau^{2} + (1 - 2\tau)\mathbb{1}\lbrace e \lt 0\rbrace$. Under $ℚ _ {\tau}[Y \mid X] = X^{\prime}\beta _ {\tau}$ and `Theorem 24.3`'s conditional density $f _ {\tau}(\cdot \mid X)$ (which ensures $ℙ[e = 0 \mid X] = 0$ $P _ {X}$-a.s.; if $ℙ[e = 0 \mid X] \gt 0$, then $ℙ[e \lt 0 \mid X] \in [\tau - ℙ[e = 0 \mid X], \tau]$ may differ from $\tau$, and when it does the formula fails for $\tau \ne 1/2$), we have $𝔼[\mathbb{1}\lbrace e \lt 0\rbrace \mid X] = ℙ[e \le 0 \mid X] - ℙ[e = 0 \mid X] = \tau$ $P _ {X}$-a.s., whence $𝔼[\psi _ {\tau}^{2} \mid X] = \tau^{2} + (1 - 2\tau)\tau = \tau(1 - \tau)$ $P _ {X}$-a.s. Under $𝔼\Vert X\Vert^{2} \lt \infty$, `Theorem 2.1` and `Theorem 2.3` give $\Omega _ {\tau} = 𝔼[XX^{\prime}\psi _ {\tau}^{2}] = 𝔼[XX^{\prime}𝔼[\psi _ {\tau}^{2} \mid X]] = \tau(1 - \tau)𝔼[XX^{\prime}] = \tau(1 - \tau)𝑸$, so $𝑽 _ {\tau} = 𝑸 _ {\tau}^{-1}\Omega _ {\tau}𝑸 _ {\tau}^{-1} = \tau(1 - \tau)𝑸 _ {\tau}^{-1}𝑸𝑸 _ {\tau}^{-1} = 𝑽 _ {\tau}^{c}$. (2) *Quantile independence (*$𝑽 _ {\tau}^{0}$): Assuming further $f _ {\tau}(0 \mid X) = f _ {\tau}(0) \gt 0$ $P _ {X}$-a.s. and $𝑸 = 𝔼[XX^{\prime}] \gt 0$, (24.19) gives $𝑸 _ {\tau} = f _ {\tau}(0)𝑸$ with inverse $𝑸 _ {\tau}^{-1} = f _ {\tau}(0)^{-1}𝑸^{-1}$, so $𝑽 _ {\tau}^{c}$ collapses to $\tau(1 - \tau)(f _ {\tau}(0)^{-1}𝑸^{-1})𝑸(f _ {\tau}(0)^{-1}𝑸^{-1}) = \frac{\tau(1 - \tau)}{f _ {\tau}(0)^{2}}𝑸^{-1} = 𝑽 _ {\tau}^{0}$ (recovering `hansen_2022_probabilitystatistics :: Theorem 11.9` and van der Vaart (1998, Corollary 21.5) when $X \equiv 1$).

**Note.** The derivation under correct specification appears in the paragraph immediately preceding the numbered summary. Here $𝑸 = 𝔼[X X^{\prime}]$ denotes the regressor second-moment matrix defined in the derivation paragraph. Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 360-364; proof lines 358-358; manuscript p. 799.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L685-L777)
