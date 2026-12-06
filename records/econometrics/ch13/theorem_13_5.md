[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.5

**Depends on:** Theorem 13.3, Theorem 13.4, Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices), Exercise 13.4, Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 comparing any positive definite weight matrix W > 0 against Omega^{-1}, inherited: Assumption 12.2

**Delivers.** Positive semidefinite matrix optimality of the efficient GMM covariance matrix (Q' Omega^{-1} Q)^{-1} within the class of linear GMM estimators.

**Statement.**
**Theorem 13.5 Efficient GMM**. Under Assumption 12.2, for any $𝑾\gt0$,

$$
    \left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}-\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} \geq 0 .
$$

The inequality " $\geq$ " can be replaced with $\text{"}\gt$" if $𝑾 \neq \Omega^{-1}$. Thus if $\widehat{\beta} _ {\mathrm{gmm}}$ is the efficient GMM estimator and $\widetilde{\beta} _ {\text {gmm }}$ is another GMM estimator, then

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {\mathrm{gmm}}\right] \leq \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {\mathrm{gmm}}\right] .
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 13.4."

**Note (addendum).** The statement asserts that $\geq$ can be replaced by strict positive definiteness $\gt$ whenever $𝑾 \neq \Omega^{-1}$. Strict inequality fails whenever $𝑾 = c\Omega^{-1}$ for any scalar $c \gt 0$, and fails for every $𝑾 \gt 0$ in the just-identified case $\ell = k$, where both covariance matrices equal $(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$.

**Note (addendum).** Mathematical completion (omitted proof of Loewner optimality and exact equality/strictness characterizations): Assume $\Omega \in ℝ^{\ell \times \ell}$ is symmetric positive definite (${\Omega \gt 0}$), $𝑸 \in ℝ^{\ell \times k}$ has $\mathop{\mathrm{rank}}\nolimits(𝑸) = k \le \ell$ (guaranteed by `Assumption 12.2`), and $𝑾 \in ℝ^{\ell \times \ell}$ is any symmetric matrix for which $𝑸^{\prime}𝑾𝑸$ is nonsingular (automatically satisfied whenever $𝑾 \gt 0$; for asymmetric $𝑾$, replace the outer right factor by $𝑾^{\prime}$). *Proof via Schur complement and orthogonal projection*: Define $𝑭 := \Omega^{1/2}𝑾𝑸(𝑸^{\prime}𝑾𝑸)^{-1} \in ℝ^{\ell \times k}$ and $𝑯 := \Omega^{-1/2}𝑸 \in ℝ^{\ell \times k}$. Direct multiplication gives $𝑭^{\prime}𝑯 = (𝑸^{\prime}𝑾𝑸)^{-1}𝑸^{\prime}𝑾\Omega^{1/2}\Omega^{-1/2}𝑸 = 𝑰 _ {k}$, $𝑭^{\prime}𝑭 = (𝑸^{\prime}𝑾𝑸)^{-1}(𝑸^{\prime}𝑾\Omega 𝑾𝑸)(𝑸^{\prime}𝑾𝑸)^{-1} =: 𝑽(𝑾)$, and $𝑯^{\prime}𝑯 = 𝑸^{\prime}\Omega^{-1}𝑸 \gt 0$. Thus the $2k \times 2k$ Gram matrix $𝑮 := [𝑭, 𝑯]^{\prime}[𝑭, 𝑯] \ge 0$ with blocks $𝑮 _ {11} = 𝑽(𝑾)$, $𝑮 _ {12} = 𝑮 _ {21}^{\prime} = 𝑰 _ {k}$, and $𝑮 _ {22} = 𝑯^{\prime}𝑯 \gt 0$ is positive semidefinite (Horn and Johnson (2012, Theorem 7.2.7)), so taking the Schur complement of $𝑯^{\prime}𝑯 \gt 0$ via Horn and Johnson (2012, Result (Eq. 7.7.5)) immediately yields $𝑽(𝑾) - (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} = 𝑭^{\prime}𝑭 - (𝑯^{\prime}𝑯)^{-1} \ge 0$! Equivalently, letting $𝑷 _ {𝑯} := 𝑯(𝑯^{\prime}𝑯)^{-1}𝑯^{\prime}$ denote the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑯)$, $𝑭^{\prime}𝑯 = 𝑰 _ {k}$ implies $𝑭^{\prime}𝑷 _ {𝑯}𝑭 = (𝑯^{\prime}𝑯)^{-1}$, giving the exact residual-Gram identity $𝑽(𝑾) - (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} = [(𝑰 _ {\ell} - 𝑷 _ {𝑯})𝑭]^{\prime}[(𝑰 _ {\ell} - 𝑷 _ {𝑯})𝑭] \ge 0$ (Hansen (1982, Theorem 3.2); Newey and McFadden (1994, Theorem 5.2)). This identity sharpens the addendum into two exact iff criteria: (1) *Equality* $𝑽(𝑾) = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$ holds if and only if $(𝑰 _ {\ell} - 𝑷 _ {𝑯})𝑭 = 0 \iff \mathop{\mathrm{col}}\nolimits(\Omega 𝑾𝑸) = \mathop{\mathrm{col}}\nolimits(𝑸) \iff 𝑸^{\prime}𝑾 = 𝑪𝑸^{\prime}\Omega^{-1}$ for some nonsingular $𝑪 \in ℝ^{k \times k}$ (Newey and McFadden (1994, Result (Eq. 5.4))), which holds for $𝑾 = c\Omega^{-1}$ ($c \ne 0$) and for *every* nonsingular $𝑾$ when $\ell = k$; (2) *Strict positive definiteness* $𝑽(𝑾) - (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} \gt 0$ holds if and only if $\mathop{\mathrm{col}}\nolimits(\Omega 𝑾𝑸) \cap \mathop{\mathrm{col}}\nolimits(𝑸) = \lbrace0\rbrace$ (which is *impossible* whenever $k \lt \ell \lt 2k$, because $\mathop{\mathrm{rank}}\nolimits(𝑰 _ {\ell} - 𝑷 _ {𝑯}) = \ell - k \lt k$ bounds the rank of the $k \times k$ difference matrix strictly below $k$!).

**Note.** The book defers the proof to Exercise 13.4, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.8 Efficient GMM. Source passage: Ch_13/Ch_13.md, lines 231-241; manuscript p. 419.

**Note (references).** (1) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L945-L1280)
