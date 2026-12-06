[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.10

**Depends on:** Definition (4.12 uncorrelated random variables), Theorem 4.9

**Regime.** Uncorrelated random variables.

**Delivers.** Additivity of variances.

**Statement.**
**Theorem 4.10** If $X$ and $Y$ are uncorrelated, then $\mathop{\mathrm{var}}\nolimits[X+Y]=\mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[Y]$.

**Proof.**
This follows from the previous theorem, since uncorrelatedness means that $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$.

**Note (addendum).** Mathematical completion: Assumes $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[Y] \lt \infty$ (inherited from `Definition 4.12` so that $\mathop{\mathrm{cov}}\nolimits(X, Y)$ and `Theorem 4.9` apply). Moreover, by `Theorem 4.9`, for any $X, Y \in L^{2}(ℙ)$ the converse also holds: $\mathop{\mathrm{var}}\nolimits[X + Y] = \mathop{\mathrm{var}}\nolimits[X] + \mathop{\mathrm{var}}\nolimits[Y]$ if and only if $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ (the $L^{2}(ℙ)$ Hilbert-space Pythagorean identity $\Vert\tilde{X} + \tilde{Y}\Vert _ {L^{2}}^{2} = \Vert\tilde{X}\Vert _ {L^{2}}^{2} + \Vert\tilde{Y}\Vert _ {L^{2}}^{2} \iff \langle \tilde{X}, \tilde{Y} \rangle _ {L^{2}} = 0$ for centered variables; Bass (2024, Chapter 19)).

**Note.** The following sentence sets the covariance term in the preceding theorem to zero. Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 673-673; proof lines 675-675; manuscript p. 92.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L177-L184). Also: [`theorem_4_10_iff`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L186-L193)
