[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Result (10.13 classical MLE normal approximation)

**Depends on:** Result (10.13 first-order likelihood expansion), Theorem 10.4, Theorem 10.5, Theorem 8.5

**Regime.** Classical MLE expansion for i.i.d. mean-zero scores, Hessian convergence and information equality, inherited: Theorems 10.4, 10.5 and 10.8.

**Delivers.** A centered normal approximation with inverse Fisher information as asymptotic covariance.

**Statement.**
This shows that the MLE converges at rate $n^{-1 / 2}$, is asymptotically normal with no bias term, and has an asymptotic variance equal to the inverse Fisher information.

**Referenced equations:**

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \simeq\left(-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right)^{-1}\left(\sqrt{n} \frac{\partial}{\partial \theta} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right) . \qquad (10.1)
$$

**Proof.**
The term in the inverse equals

$$
    \frac{1}{n} \sum _ {i=1}^{n}-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \theta _ {0}\right) \xrightarrow[p]{ } 𝔼\left[-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \theta _ {0}\right)\right]=ℋ _ {\theta} .
$$

The second term in (10.1) equals

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℐ _ {\theta}\right)
$$

by the CLT since the vectors $\frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \theta _ {0}\right)$ are mean zero (Theorem 10.4), i.i.d., and have variance $ℐ _ {\theta}$. We deduce that

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \underset{d}{\longrightarrow} ℋ _ {\theta} \mathrm{N}\left(0, ℐ _ {\theta}\right)=\mathrm{N}\left(0, ℋ _ {\theta}^{-1} ℐ _ {\theta} ℋ _ {\theta}^{-1}\right)=\mathrm{N}\left(0, ℐ _ {\theta}^{-1}\right)
$$

where the final equality is the Information Equality (Theorem 10.5).

**Note (printed slip).** In the limiting-distribution display, H_θ N(0, I_θ) omits the inverse exponent; read H_θ⁻¹ N(0, I_θ).

**Note (addendum).** Mathematical completion: Completing the classical $C^{2}$ derivation (Newey and McFadden (1994, Theorem 3.3), van der Vaart (1998, Theorem 5.41)) requires controlling the intermediate Hessian $\widetilde{ℋ} _ {n}$ from `Result (10.13 first-order likelihood expansion)` rather than merely $-\nabla _ {\theta}^{2}\bar{\ell} _ {n}(\theta _ {0})$, and assuming $ℋ _ {\theta} \gt 0$ (nonsingular) and $𝔼\Vert S\Vert^{2} \lt \infty$. If $\theta \mapsto \log f(X \mid \theta)$ is $C^{2}$ a.s. on a compact ball $\overline{U} = \overline{B(\theta _ {0}, r)} \subseteq \mathop{\mathrm{int}}\nolimits(\Theta)$ with $𝔼[\sup _ {\theta \in \overline{U}}(\Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert + \Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert)] \lt \infty$, then `Theorem 18.2` (part (c)) and `Result (10.7 expected single-observation Hessian)` give $\sup _ {\theta \in \overline{U}}\Vert-\nabla _ {\theta}^{2}\bar{\ell} _ {n}(\theta) - ℋ _ {\theta}(\theta)\Vert \xrightarrow{p} 0$ with $ℋ _ {\theta}(\cdot)$ continuous on $\overline{U}$; since $\widehat{\theta} \xrightarrow{p} \theta _ {0}$, every row point $\widetilde{\theta} _ {n,j} \xrightarrow{p} \theta _ {0}$ and $\Vert\widetilde{ℋ} _ {n} - ℋ _ {\theta}\Vert \xrightarrow{p} 0$. Because $ℋ _ {\theta} \gt 0$ lies in the open set $\lbrace 𝑨 \in ℝ^{m \times m} : \det 𝑨 \ne 0\rbrace$, $ℙ(\det \widetilde{ℋ} _ {n} \ne 0 \text{ and } \widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\overline{U})) \to 1$ and `Theorem 7.7` gives $\widetilde{ℋ} _ {n}^{-1} \xrightarrow{p} ℋ _ {\theta}^{-1}$. Combining this with $\sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}) \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta})$ (`Theorem 8.5`) via `Theorem 8.6` and `Theorem 8.7` yields the asymptotically linear representation $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = ℋ _ {\theta}^{-1}\sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}) + o _ {p}(1)$ (Newey and McFadden (1994, Definition (asymptotic linearity and the influence function))), which under `Theorem 10.5` ($ℐ _ {\theta} = ℋ _ {\theta}$) has influence function $ℐ _ {\theta}^{-1}S$ and limit $\mathrm{N}(0, ℐ _ {\theta}^{-1})$. Here 'no bias term' and 'asymptotic variance $ℐ _ {\theta}^{-1}$' refer to the mean and covariance of the limiting Gaussian law, not finite-sample moments of $\sqrt{n}(\widehat{\theta} - \theta _ {0})$.

**Note.** The text applies the Hessian probability limit and the score CLT to equation (10.1). It calls this a sketch of the classical argument. Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 835-835; proof lines 815-833; manuscript p. 210.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L1299-L1436)
