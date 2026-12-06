[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.12

**Depends on:** Definition (13.19 GMM distance statistic), Result (13.15 closed-form linearly constrained GMM estimator), Theorem 13.4, Assumption 12.2, Assumption 7.3

**Regime.** i.i.d. linear IV observations under Assumption 12.2, continuously differentiable q-dimensional restriction r(beta) = theta_0 with full-rank Jacobian under Assumption 7.3, consistent efficient weight matrix estimates, and null hypothesis H_0, inherited: Assumption 12.2, Assumption 7.3

**Delivers.** Asymptotic chi-square distribution with q degrees of freedom and asymptotic size alpha for the GMM distance test.

**Statement.**
**Theorem 13.12** Under Assumption 12.2, Assumption 7.3, and $ℍ _ {0}$, then as $n \rightarrow$ $\infty, D \xrightarrow[d]{ } \chi _ {q}^{2}$. For $c$ satisfying $\alpha=1-G _ {q}(c), ℙ\left[D\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$. The test "Reject $ℍ _ {0}$ if $D\gt c$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

**Proof.**
Set $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{cgmm}}$ and $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{gmm}}$. By standard covariance matrix analysis $\widehat{\Omega} \underset{p}{\longrightarrow} \Omega$ and $\widetilde{\Omega} \underset{p}{\longrightarrow} \Omega$. Thus we can replace $\widehat{\Omega}$ and $\widetilde{\Omega}$ in the criteria without affecting the asymptotic distribution. In particular

$$
    \begin{aligned}
    \widetilde{J}\left(\widehat{\beta} _ {\mathrm{cgmm}}\right) & =\frac{1}{n} \widetilde{𝒆}^{\prime} 𝒁 \widetilde{\Omega}^{-1} 𝒁^{\prime} \widetilde{𝒆} \cr
    & =\frac{1}{n} \widetilde{𝒆}^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widetilde{𝒆}+o _ {p}(1) . \qquad (13.25)
    \end{aligned}
$$

Now observe that

$$
    𝒁^{\prime} \widetilde{𝒆}=𝒁^{\prime} \widehat{𝒆}-𝒁^{\prime} 𝑿\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) .
$$

Thus

$$
    \begin{aligned}
    \frac{1}{n} \widetilde{𝒆}^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widetilde{𝒆} & =\frac{1}{n} \widehat{𝒆}^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widehat{𝒆}-\frac{2}{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widehat{𝒆} \cr
    & +\frac{1}{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} 𝑿\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) \cr
    & =\widehat{J}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)+\frac{1}{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} 𝑿\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) \qquad (13.26)
    \end{aligned}
$$

where the second equality holds because $𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} 𝒁^{\prime} \widehat{𝒆}=0$ is the first-order condition for $\widehat{\beta} _ {\mathrm{gmm}}$. By (13.16) and Theorem 13.4, under $ℍ _ {0}$

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) & =-\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right)+o _ {p}(1) \cr
    & \xrightarrow[d]{ }\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} 𝑹 Z \qquad (13.27)
    \end{aligned}
$$

where

$$
    \begin{aligned}
    Z & \sim \mathrm{\nobreakspace N}\left(0, 𝑽 _ {𝑹}\right)  \qquad (13.28)\cr
    𝑽 _ {𝑹} & =\left(𝑹 𝑽^{\prime}\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} 𝑹\right)^{-1} .
    \end{aligned}
$$

Putting together (13.25), (13.26), (13.27) and (13.28),

$$
    \begin{aligned}
    D & =\widetilde{J}\left(\widehat{\beta} _ {\mathrm{cgmm}}\right)-\widehat{J}\left(\widehat{\beta} _ {\mathrm{gmm}}\right) \cr
    & =\sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right)^{\prime} \frac{1}{n} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} \frac{1}{n} 𝒁^{\prime} 𝑿 \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\widehat{\beta} _ {\mathrm{gmm}}\right) \cr
    & \xrightarrow[d]{ } Z^{\prime} 𝑽 _ {𝑹}^{-1} Z \sim \chi _ {q}^{2}
    \end{aligned}
$$

because $𝑽 _ {𝑹}\gt0$ and Z is $q \times 1$.

**Note (printed slip).** In (13.28) of the proof, the covariance formula prints $𝑽 _ {𝑹} = (𝑹𝑽^{\prime}(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑹)^{-1}$ with a spurious $𝑽$; read $𝑽 _ {𝑹} = (𝑹^{\prime}(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑹)^{-1}$.

**Note (addendum).** Mathematical completion (completing the nonlinear expansion and covariance-replacement step in the proof): Assume `Assumption 12.2` (including ${\Omega \gt 0}$ and $𝔼[Z e] = 0$), `Assumption 7.3` ($r : ℝ^{k} \to ℝ^{q}$ with $1 \le q \le k$, $C^{1}$ near $\beta$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ for $𝑹 = \frac{\partial}{\partial\beta}r(\beta)^{\prime}$), that $\widehat{\beta} _ {\mathrm{cgmm}}$ exists, i.e. attains $\min _ {r(b) = \theta _ {0}}\widetilde{J}(b)$, with probability tending to one (a closed constraint set does not guarantee this: for $r(b) = b _ {1} - e^{b _ {2}}$, $X = (1, D)^{\prime}$ with $D$ the indicator of $W _ {1} \gt 0$, and $Z = (1, W _ {1}, W _ {2})^{\prime}$, on a subevent of $\lbrace D _ {1} = \cdots = D _ {n} = 0\rbrace$ with positive probability for every $n$ the criterion depends on $b$ only through $b _ {1}$ and is minimized at some $b _ {1} \le 0$, so no constrained minimizer exists), $\widehat{\Omega} \xrightarrow{p} \Omega$, $\widetilde{\Omega} \xrightarrow{p} \Omega$, $\alpha \in (0, 1)$, and $ℍ _ {0} : r(\beta) = \theta _ {0}$. Three steps make the printed proof in Section 13.28 completely rigorous for *nonlinear* $r(\beta)$: (1) *Justification of (13.25)*: Applying `Theorem 13.11` to $r _ {\theta _ {0}}(b) := r(b) - \theta _ {0}$ gives $\widehat{\beta} _ {\mathrm{cgmm}} - \beta = O _ {p}(n^{-1/2})$, so $n^{-1/2}𝒁^{\prime}\widetilde{𝒆} = n^{-1/2}𝒁^{\prime}𝒆 - (n^{-1}𝒁^{\prime}𝑿)\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = O _ {p}(1)$ under $ℍ _ {0}$ and $𝔼[Z e] = 0$; since $\Vert\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1}\Vert \xrightarrow{p} 0$ (`Theorem 6.6`), $\vert n^{-1}\widetilde{𝒆}^{\prime}𝒁(\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1})𝒁^{\prime}\widetilde{𝒆}\vert \le \Vert n^{-1/2}𝒁^{\prime}\widetilde{𝒆}\Vert^{2}\Vert\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1}\Vert = O _ {p}(1)o _ {p}(1) = o _ {p}(1)$, establishing (13.25). (2) *Nonlinear replacement for (13.16) in (13.27)*: The printed proof invokes linear (13.16), whereas `Theorem 13.12` allows nonlinear $r$; by the KKT/MVT linearization proved in `Theorem 13.11` (with $𝑾 = \Omega^{-1}$, so $𝑽 _ {\beta} = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$) and $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) = 𝑽 _ {\beta}𝑸^{\prime}\Omega^{-1}(n^{-1/2}𝒁^{\prime}𝒆) + o _ {p}(1)$, subtracting unconstrained from constrained expansions gives $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}}) = -𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) + o _ {p}(1) \xrightarrow{d} 𝑽 _ {\beta}𝑹Z$ where $Z := -(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}U _ {\beta} \sim \mathrm{N}(0, 𝑽 _ {𝑹})$ for $U _ {\beta} \sim \mathrm{N}(0, 𝑽 _ {\beta})$ and $𝑽 _ {𝑹} := (𝑹^{\prime}(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑹)^{-1} \gt 0$ (correcting the typo in (13.28) and noting $-Z \stackrel{d}{=} Z$). (3) $\chi _ {q}^{2}$ *limit, Wald equivalence, and size* $\alpha$: Since $\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸} \xrightarrow{p} 𝑽 _ {\beta}^{-1}$, (13.26) and `Theorem 6.7` yield $D = W + o _ {p}(1) \xrightarrow{d} (𝑽 _ {\beta}𝑹Z)^{\prime}𝑽 _ {\beta}^{-1}(𝑽 _ {\beta}𝑹Z) = Z^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)Z = Z^{\prime}𝑽 _ {𝑹}^{-1}Z \sim \chi _ {q}^{2}$ (`Theorem 5.3`, item 5; Newey and McFadden (1994, Theorem 9.2)), and continuity of $G _ {q}$ at $c = G _ {q}^{-1}(1 - \alpha)$ gives $ℙ[D \gt c \mid ℍ _ {0}] \to \alpha$.

**Note.** Section 13.28 gives the proof for a linear restriction using (13.16), which depends on Exercise 13.6, marked UNVERIFIED (an exercise posed without a solution). Section 13.19 Distance Test. Source passage: Ch_13/Ch_13.md, lines 611-611; proof lines 880-933; manuscript p. 428.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1330-L1463). Also: [`theorem_13_12`](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1281-L1328)
