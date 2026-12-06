[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.11 posterior odds decision rule)

**Depends on:** Definition (16.11 Bayes test), Definition (16.11 prior odds and Bayes Factor)

**Regime.** Two models with specified prior probabilities and marginal likelihoods. No moment condition.

**Delivers.** Bayes decision rule using prior odds and the Bayes Factor.

**Statement.**
Thus we select $ℍ _ {2}$ over $ℍ _ {1}$ is the posterior odds exceed 1, or equivalently if the prior odds multiplied by the Bayes Factor exceeds one. When models are given equal prior probability we select $ℍ _ {2}$ over $ℍ _ {1}$ when the Bayes Factor exceeds one.

**Proof.**
When comparing two models, say $ℍ _ {1}$ versus $ℍ _ {2}$, we select $ℍ _ {2}$ if

$$
    \pi _ {1} m _ {1}(X)\lt\pi _ {2} m _ {2}(X)
$$

or equivalently if

$$
    1\lt\frac{\pi _ {2}}{\pi _ {1}} \frac{m _ {2}(X)}{m _ {1}(X)} .
$$

**Note (addendum).** Mathematical completion: Requires $\pi _ {1} \gt 0$, $0 \lt m _ {1}(X) \lt \infty$, and $m _ {2}(X) \lt \infty$ (along with $0 \lt \sum _ {i=1}^{J} \pi _ {i}m _ {i}(X) \lt \infty$), so $\pi _ {1}m _ {1}(X) \gt 0$ and dividing $\pi _ {1}m _ {1}(X) \lt \pi _ {2}m _ {2}(X)$ by $\pi _ {1}m _ {1}(X)$ preserves the strict inequality while cancelling the common normalizing denominator of $\pi _ {2}(X)/\pi _ {1}(X) = (\pi _ {2}/\pi _ {1})(m _ {2}(X)/m _ {1}(X))$; when $\pi _ {1} = \pi _ {2} \gt 0$, $\pi _ {2}/\pi _ {1} = 1$ reduces the rule to $m _ {2}(X)/m _ {1}(X) \gt 1$ (and at the tie $\pi _ {2}(X)/\pi _ {1}(X) = 1$, posterior expected ${0}\text{-}{1}$ losses of $ℍ _ {1}$ and $ℍ _ {2}$ are equal; in the statement, `Note (printed slip)` flags "is the posterior odds exceed 1" for "if the posterior odds exceed 1"). Under Laplace's approximation (`hansen_2022_econometrics :: Theorem 28.1`), $2\log(m _ {2}(X)/m _ {1}(X)) = \mathrm{BIC} _ {1} - \mathrm{BIC} _ {2} + O _ {p}(1)$, so $m _ {2}(X)/m _ {1}(X) \gt 1$ is approximated in large samples by selecting $ℍ _ {2}$ when $\mathrm{BIC} _ {2} \lt \mathrm{BIC} _ {1}$ (`hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`).

**Note.** The two preceding displays rewrite the comparison of posterior model probabilities as a comparison of odds. Section 16.11 Bayesian Hypothesis Testing. Source passage: Ch_16/Ch_16.md, lines 570-570; proof lines 557-567; manuscript p. 331.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/HPDModelSelectionAndSampling.lean#L168-L189)
