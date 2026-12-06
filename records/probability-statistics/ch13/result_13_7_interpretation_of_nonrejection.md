[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Result (13.7 interpretation of nonrejection)

**Depends on:** Definition 13.6, Definition 13.7

**Regime.** Classical size-controlled tests, alternatives with power below one, no moment condition.

**Delivers.** Failure to reject is compatible with a false null hypothesis.

**Statement.**
Spoiler alert: The decision "Accept $ℍ _ {0}$" does not mean $ℍ _ {0}$ is true.

**Proof.**
The classical approach prioritizes the control of Type I error. This means we require strong evidence to reject $ℍ _ {0}$. The size of a test is set to be a small number, typically 0.05. Continuity of the power function means that power is small (close to 0.05) for alternatives close to the null hypothesis. Power can also be small for alternatives far from the null hypothesis when the amount of information in the data is small. Suppose the power of a test is 25\%. This means that in 3 of 4 samples the test does not reject even though the null hypothesis is false and the alternative hypothesis is true. If the power is 50\% the likelihood of accepting the null hypothesis is equal to a coin flip. Even if the power is 80\% the probability is 20\% that the null hypothesis is accepted. The bottom line is that failing to reject $ℍ _ {0}$ does not meant that $ℍ _ {0}$ is true.

**Note (addendum).** Mathematical completion: Formally, for any non-trivial $\text{size-}\alpha$ test ($\alpha \in (0, 1){}$), the acceptance region $S _ {0}$ satisfies $P _ {F _ {0}}^{\otimes n}(S _ {0}) = 1 - \alpha \gt 0$; hence for every alternative $F \in ℱ _ {1}$ with $P _ {F _ {0}}^{\otimes n} \ll P _ {F}^{\otimes n}$ (Bass (2024, Definition 13.1); e.g., any parametric model whose density support does not vary with $\theta$), $P _ {F}^{\otimes n}(S _ {0}) = 1 - \pi(F) \gt 0$, so nonrejection occurs with strictly positive probability under $F$ (and in a Bayesian model with positive prior mass on both $ℍ _ {0}$ and $ℍ _ {1}$, $ℙ[ℍ _ {1} \mid X \in S _ {0}] \gt 0$). Furthermore, whenever $\theta \mapsto P _ {\theta}^{\otimes n}$ is continuous at $\theta _ {0}$ in total variation distance (for instance via Scheffé's theorem when $\theta \mapsto f(x \mid \theta)$ is $\mu$-a.e. continuous at $\theta _ {0}$), $\vert\pi(\theta) - \alpha\vert = \vert 𝔼 _ {\theta}[\psi] - 𝔼 _ {\theta _ {0}}[\psi]\vert \le \Vert P _ {\theta}^{\otimes n} - P _ {\theta _ {0}}^{\otimes n}\Vert _ {\mathrm{TV}} = \frac{1}{2}\int \vert f _ {n}(x \mid \theta) - f _ {n}(x \mid \theta _ {0})\vert\thinspace d\mu^{\otimes n}(x) \to 0$ as $\theta \to \theta _ {0}$, proving $\lim _ {\theta \to \theta _ {0}}(1 - \pi(\theta)) = 1 - \alpha \gt 0$.

**Note.** The next paragraph relates acceptance under an alternative to the power and illustrates the argument at three power levels. The following paragraph recommends the wording “Fail to Reject” for this decision. Section 13.7 What Does "Accept $ℍ _ {0}$" Mean About $ℍ _ {0}$? Source passage: Ch_13/Ch_13.md, lines 273-273; proof lines 275-275; manuscript p. 282.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L304-L318)
