[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.1

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function), Definition (13.4 linear IV sample moment equations), Definition (13.5 overidentified linear IV moment model)

**Regime.** Deterministic sample moment minimization in the linear IV model with positive definite weight matrix W and invertible weighted cross-product matrix X'ZWZ'X. No moment condition.

**Delivers.** Closed-form linear GMM estimator in terms of the regressor matrix, instrument matrix, outcome vector, and weight matrix.

**Statement.**
**Theorem 13.1** For the overidentified IV model

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) . \qquad (13.6)
$$

**Referenced equations:**

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)=\frac{1}{n}\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right) . \qquad (13.4)
$$

**Proof.**
Given (13.5) the sample moment equations are (13.4). The GMM criterion can be written as

$$
    J(\beta)=n\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right)^{\prime} 𝑾\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right) .
$$

The GMM estimator minimizes $J(\beta)$. The first order conditions are

$$
    \begin{aligned}
    0 & =\frac{\partial}{\partial \beta} J(\widehat{\beta}) \cr
    & =2 \frac{\partial}{\partial \beta} \bar{g} _ {n}(\widehat{\beta})^{\prime} 𝑾 \bar{g} _ {n}(\widehat{\beta}) \cr
    & =-2\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) 𝑾\left(\frac{1}{n} 𝒁^{\prime}(𝒀-𝑿 \widehat{\beta})\right) .
    \end{aligned}
$$

The solution is given as follows.

**Note (printed slip).** Substituting the sample moment average (13.4) into $J(\beta) = n\bar{g} _ {n}(\beta)^{\prime}𝑾\bar{g} _ {n}(\beta)$ multiplies $(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)^{\prime}𝑾(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)$ by $n$ rather than $n^{-1}$, and the displayed first-order conditions omit the factor $n$ when differentiating $J(\beta)$; scalar rescaling leaves the minimizer (13.6) unchanged.

**Note (addendum).** Mathematical completion (second-order global optimality and exact rank conditions): Assume $𝒀 \in ℝ^{n}$, $𝑿 \in ℝ^{n \times k}$, $𝒁 \in ℝ^{n \times \ell}$ ($\ell \ge k \ge 1$), and symmetric $𝑾 \in ℝ^{\ell \times \ell}$ with $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (requiring $n \ge k$; more generally, $𝑾 \ge 0$ with $𝑴 := 𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 \gt 0$). By `Theorem A.4` (Horn and Johnson (2012, Theorem 7.2.7)), writing $𝑾 = 𝑾^{1/2}𝑾^{1/2}$ gives $𝑴 = (𝑾^{1/2}𝒁^{\prime}𝑿)^{\prime}(𝑾^{1/2}𝒁^{\prime}𝑿) \gt 0$ if and only if $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (counterexample without full rank: if $𝒁^{\prime}𝑿 = 0$, $J(\beta)$ is constant in $\beta$, every $\beta \in ℝ^{k}$ minimizes $J(\beta)$, and $𝑴^{-1}$ fails to exist). Correcting the scalar factor in the printed proof, substituting (13.4) into $J(\beta) = n\bar{g} _ {n}(\beta)^{\prime}𝑾\bar{g} _ {n}(\beta)$ gives $J(\beta) = n^{-1}(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)^{\prime}𝑾(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)$. To prove that $\widehat{\beta} _ {\mathrm{gmm}} := 𝑴^{-1}𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝒀$ in (13.6) is the *unique global minimizer* on $ℝ^{k}$ (extending the printed first-order check, where line 2 means $2(\frac{\partial}{\partial\beta^{\prime}}\bar{g} _ {n}(\widehat{\beta}))^{\prime}𝑾\bar{g} _ {n}(\widehat{\beta})$ by `Theorem A.6` and symmetry of $𝑾$), note $𝑿^{\prime}𝒁𝑾(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\widehat{\beta} _ {\mathrm{gmm}}) = 0$; hence for every $\beta \in ℝ^{k}$, writing $𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta = (𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\widehat{\beta} _ {\mathrm{gmm}}) - 𝒁^{\prime}𝑿(\beta - \widehat{\beta} _ {\mathrm{gmm}})$ eliminates the cross term by symmetry of $𝑾$ and yields $J(\beta) = J(\widehat{\beta} _ {\mathrm{gmm}}) + n^{-1}(\beta - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}}) \gt J(\widehat{\beta} _ {\mathrm{gmm}})$ whenever $\beta \ne \widehat{\beta} _ {\mathrm{gmm}}$.

**Note.** Section 13.6 writes the linear IV GMM criterion and solves its first-order conditions immediately before the theorem. Section 13.6 GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 165-169; proof lines 147-163; manuscript p. 417.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L428-L524)
