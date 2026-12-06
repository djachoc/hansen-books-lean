[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Result (13.11 most powerful normal mean test)

**Depends on:** Theorem 13.5, Example (13.10 normal mean known variance)

**Regime.** Normal sampling with known variance, simple null and a fixed larger mean under the simple alternative, tests of equal size.

**Delivers.** Most powerful one-sided known-variance t test for the specified alternative.

**Statement.**
In the previous section we found that in the normal sampling model with known variance the LR test of simple hypotheses is identical to a t test using a known variance. The Neyman-Pearson Lemma shows that the latter is the most powerful test of this hypothesis in this model.

**Proof.**
The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\mathrm{LR} _ {n}\gt c$ for some $c$, which is the same as rejecting if

$$
    T=\sqrt{n}\left(\frac{\bar{X} _ {n}-\theta _ {0}}{\sigma}\right)\gt b
$$

for some $b$. Set $b=Z _ {1-\alpha}$ so that

$$
    ℙ\left[T\gt Z _ {\alpha} \mid \theta _ {0}\right]=1-\Phi\left(Z _ {1-\alpha}\right)=\alpha .
$$

We find that the likelihood ratio test of simple hypotheses for the normal model with known variance is identical to a t-test with known variance.

**Note (printed slip).** In the proof, the null rejection probability prints ℙ[T > Zα &#124; θ₀] on the left; read ℙ[T > Z₁₋α &#124; θ₀], matching b = Z₁₋α and 1 − Φ(Z₁₋α).

**Note (addendum).** Mathematical completion: Requires $(X _ {1}, \dots, X _ {n})$ i.i.d. $\mathrm{N}(\theta, \sigma^{2})$ with known ${\sigma \gt 0}$, fixed $\theta _ {1} \gt \theta _ {0}$, and $\alpha \in (0, 1)$ (van der Vaart (1998, Proposition 15.2)). Because $T = \sqrt{n}(\bar{X} _ {n} - \theta _ {0})/\sigma \sim \mathrm{N}(0, 1)$ under $\theta _ {0}$ is atomless, the Neyman-Pearson boundary event $\lbrace L _ {n}(\theta _ {1}) = k L _ {n}(\theta _ {0})\rbrace = \lbrace T = Z _ {1-\alpha}\rbrace$ has $(P _ {\theta _ {0}}^{\otimes n} + P _ {\theta _ {1}}^{\otimes n})$-measure zero, so no boundary randomization ($\gamma$) is needed in `Theorem 13.5` and $\psi(X) = \mathbb{1}\lbrace T \gt Z _ {1-\alpha}\rbrace$ is the unique (up to Lebesgue-null sets) most powerful test among all—including $\text{randomized—level-}\alpha$ tests of $ℍ _ {0} : \theta = \theta _ {0}$ against $ℍ _ {1} : \theta = \theta _ {1}$.

**Note.** The end of the normal example in Section 13.10 establishes the identical rejection rule. The statement then applies the Neyman-Pearson Lemma to that rule. Section 13.11 Neyman-Pearson Lemma. Source passage: Ch_13/Ch_13.md, lines 490-490; proof lines 435-447; manuscript p. 287.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L615-L780)
