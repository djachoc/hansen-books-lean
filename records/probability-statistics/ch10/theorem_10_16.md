[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.16

**Depends on:** Theorem 10.9, Definition 10.12, Result (10.13 classical MLE normal approximation)

**Regime.** i.i.d. sample under the conditions of Theorem 10.9 except its information equality assumption.

**Delivers.** Root-n asymptotic normality about the pseudo-true parameter with sandwich covariance.

**Statement.**
**Theorem 10.16** Assume the conditions of Theorem 10.9 hold excluding Assumption 6. Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℋ _ {\theta}^{-1} ℐ _ {\theta} ℋ _ {\theta}^{-1}\right) .
$$

**Proof.**
We can derive the asymptotic distribution of the MLE under mis-specification using exactly the same steps as under correct specification. Examining our informal derivation of Theorem 10.9, the only place where the correct specification assumption is used in in the final equality. Omitting this step we have the following asymptotic distribution.

**Note (addendum).** Mathematical completion: In the informal derivation (`Result (10.13 classical MLE normal approximation)`), correct specification was invoked *twice*: not only in the final step $ℐ _ {\theta} = ℋ _ {\theta}$, but also when citing `Theorem 10.4` to assert $𝔼[S] = 0$ (since `Theorem 10.4` explicitly assumed correct specification). Nevertheless, under the stated hypotheses of `Theorem 10.16`—assumptions 1–5 of `Theorem 10.9` plus `Theorem 10.8`, assuming $f(X \mid \theta) \gt 0$ and differentiability of $\theta \mapsto \log f(X \mid \theta)$ a.s. on an open convex ball $U = B(\theta _ {0}, r) \subseteq 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ with measurable $B(X)\text{—}𝔼[S] = 0$ still holds without correct specification (White (1982, Theorem 3.2), van der Vaart (1998, Theorem 5.23)): as proved in Step 1 of `Theorem 10.9`, assumptions 1 and 3 yield the uniform envelope $\Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert \le \Vert S\Vert + r B(X) \in L^{2} \subseteq L^{1}$ on $U$, so `Theorem A.14` and `Theorem A.26` give $𝔼[S] = \nabla _ {\theta}\ell(\theta _ {0}) = 0$ because the pseudo-true parameter $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ maximizes $\ell$ over $\Theta$. Hence $\mathop{\mathrm{var}}\nolimits[S] = 𝔼[SS'] = ℐ _ {\theta} \ge 0$ (assuming additionally $ℐ _ {\theta} \gt 0$ if a strictly non-degenerate Gaussian limit is required), and Steps 2–3 of the empirical-process proof of `Theorem 10.9`—which never use assumption 6 (`hansen_2022_econometrics :: Theorem 22.4`, `hansen_2022_econometrics :: Theorem 25.3`)—deliver $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = ℋ _ {\theta}^{-1}\sqrt{n}\bar{s} _ {n}(\theta _ {0}) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1})$.

**Note.** The paragraph immediately before the theorem invokes the earlier classical derivation with its final information-equality step omitted. The reference to Theorem 10.9 imports its first five additional conditions and the conditions of Theorem 10.8. Section 10.18 Distribution of the MLE under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1060-1064; proof lines 1058-1058; manuscript p. 216.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (3) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1522-L1582). Also: [`theorem_10_16`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L25-L635)
