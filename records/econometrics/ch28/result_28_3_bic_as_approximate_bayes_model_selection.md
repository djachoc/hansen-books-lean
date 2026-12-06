[Econometrics: records](../README.md) / [`ch28`](README.md)

### Result (28.3 BIC as approximate Bayes model selection)

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.3 Schwarz Criterion and marginal likelihood), Theorem 28.1

**Regime.** Candidate parametric models with equal prior model probabilities under the regularity conditions of Theorem 28.1.

**Delivers.** Equivalence between selecting the model with highest approximate posterior probability (marginal likelihood) and minimizing BIC.

**Statement.**
Finding the model with highest marginal likelihood is the same as finding the model with lowest value of $-2 \log p(Y)$. Theorem 28.1 shows that the latter approximately equals the BIC. BIC selection picks the model with the lowest ${ }^{1}$ value of BIC. Thus BIC selection is approximate Bayes selection.

The above discussion concerned two models but applies to any number of models. BIC selection picks the model with the smallest BIC. For implementation you simply estimate each model, calculate its BIC, and compare.

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

**Proof.**
Now suppose that we have two models $ℳ _ {1}$ and $ℳ _ {2}$ which have marginal likelihoods $p _ {1}(Y)$ and $p _ {2}(Y)$. Assume that both models have equal prior probability. Bayes Theorem states that the probability that a model is true given the data is proportional to its marginal likelihood. Specifically

$$
    \begin{aligned}
    ℙ\left[ℳ _ {1} \mid Y\right] & =\frac{p _ {1}(Y)}{p _ {1}(Y)+p _ {2}(Y)} \cr
    ℙ\left[ℳ _ {2} \mid Y\right] & =\frac{p _ {2}(Y)}{p _ {1}(Y)+p _ {2}(Y)} .
    \end{aligned}
$$

Bayes selection picks the model with highest probability. Thus if $p _ {1}(Y)\gt p _ {2}(Y)$ we select $ℳ _ {1}$. If $p _ {1}(Y)\lt p _ {2}(Y)$ we select $ℳ _ {2}$.

**Note (addendum).** Mathematical completion: For $M \ge 2$ candidate models $ℳ _ {1}, \dots, ℳ _ {M}$ dominated by a common measure $\mu^{\otimes n}$ with equal prior probabilities $ℙ[ℳ _ {m}] = 1/M$ and *proper* within-model priors $\int _ {\Theta _ {m}}\pi _ {m}(\theta _ {m})\thinspace d\theta _ {m} = 1$ ($\pi _ {m}(\theta _ {m,0}) \gt 0$) satisfying $0 \lt \sum _ {m=1}^{M}p _ {m}(Y) \lt \infty$ (`hansen_2022_probabilitystatistics :: Definition (16.11 posterior model probability)`), Bayes' rule gives $ℙ[ℳ _ {m} \mid Y] = p _ {m}(Y)/\sum _ {j=1}^{M}p _ {j}(Y)$, so $\mathop{\mathrm{argmax}}\nolimits _ {m}ℙ[ℳ _ {m} \mid Y] = \mathop{\mathrm{argmin}}\nolimits _ {m}(-2\log p _ {m}(Y))$. Two qualifications govern the BIC approximation $-2\log p _ {m}(Y) = \mathrm{BIC} _ {m} + R _ {m,n}$ with $R _ {m,n} = O _ {p}(1)$: (1) improper flat priors $\pi _ {m}(\theta _ {m}) = C _ {m}$ cannot be used directly in Bayes factors across distinct dimensions $K _ {1} \ne K _ {2}$ because $p _ {1}(Y)/p _ {2}(Y) \propto C _ {1}/C _ {2}$ is arbitrary (the Bartlett–Lindley paradox); and (2) dropping $R _ {m,n} = O _ {p}(1)$ leaves the selected model unchanged w.p.a. 1 whenever $\vert\mathrm{BIC} _ {m} - \mathrm{BIC} _ {j}\vert \xrightarrow{p} \infty$ (e.g., when KLICs or dimensions $K _ {m} \ne K _ {j}$ differ), whereas when two models have $\vert\mathrm{BIC} _ {m} - \mathrm{BIC} _ {j}\vert = O _ {p}(1)$ (equal dimension and equal KLIC, or Pitman local alternatives), $R _ {m,n} - R _ {j,n}$ affects the exact posterior odds.

**Note.** The two-model Bayes' Theorem derivation appears immediately before the stated conclusion. Footnote 1 notes that when BIC is negative, selecting the lowest value means taking the most negative value. Section 28.3 Bayesian Information Criterion. Source passage: Ch_28/Ch_28.md, lines 148-150; proof lines 137-146; manuscript p. 873.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L479-L501). Also: [`result_28_3_bic_approximate_bayes_model`](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L443-L476)
