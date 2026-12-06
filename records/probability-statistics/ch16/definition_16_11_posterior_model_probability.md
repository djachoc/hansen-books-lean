[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.11 posterior model probability)

**Depends on:** Definition (16.3 marginal likelihood)

**Statement.**
Assume that we have a set of $J$ models, or hypotheses, denoted as $ℍ _ {j}$ for $j=1, \ldots, J$. Each model $ℍ _ {j}$ consists of a parametric density $f _ {j}\left(x \mid \theta _ {j}\right)$ with vector-valued parameter $\theta _ {j}$, likelihood function $L _ {j}\left(X \mid \theta _ {j}\right)$, prior density $\pi _ {j}\left(\theta _ {j}\right)$, marginal likelihood $m _ {j}(X)$, and posterior density $\pi _ {j}\left(\theta _ {j} \mid X\right)$. In addition we specify the prior probability that each model is true,

$$
    \pi _ {j}=ℙ\left[ℍ _ {j}\right]
$$

with

$$
    \sum _ {j=1}^{J} \pi _ {j}=1 .
$$

By Bayes Rule, the posterior probability that model $ℍ _ {j}$ is the true model is

$$
    \pi _ {j}(X)=ℙ\left[ℍ _ {j} \mid X\right]=\frac{\pi _ {j} m _ {j}(X)}{\sum _ {i=1}^{J} \pi _ {i} m _ {i}(X)} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\pi _ {j}(X)$ across $J \ge 2$ possibly non-nested models requires: (1) all $J$ model likelihoods $L _ {1}(x \mid \theta _ {1}), \dots, L _ {J}(x \mid \theta _ {J})$ must be Radon-Nikodym densities with respect to the *same* $\sigma$-finite dominating measure $\mu^{\otimes n}$ on $(𝒳^{n}, 𝒜^{\otimes n})$ (while the parameter spaces $(\Theta _ {j}, ℬ _ {\Theta _ {j}}, \nu _ {j})$ may have arbitrary distinct dimensions $k _ {j}$, including $k _ {j} = 0$ for a point null where $\nu _ {j} = \delta _ {\theta _ {j,0}}$ and $m _ {j}(X) = L _ {j}(X \mid \theta _ {j,0}){}$); (2) $\pi _ {j} \ge 0$ with $\sum _ {j=1}^{J} \pi _ {j} = 1$ and *proper* within-model priors $\int _ {\Theta _ {j}} \pi _ {j}(\theta _ {j})\thinspace d\nu _ {j}(\theta _ {j}) = 1$; and (3) $0 \lt \bar{m}(X) := \sum _ {i=1}^{J} \pi _ {i}m _ {i}(X) \lt \infty$ (which holds $\bar{P} _ {X}$-almost surely under $d\bar{P} _ {X} = \bar{m}\thinspace d\mu^{\otimes n}$ by Bass (2024, Theorem 11.3)). Proper within-model priors are indispensable here (unlike within-model estimation in `Definition (16.3 posterior density)`): scaling an improper prior $\pi _ {j}(\theta _ {j})$ by an arbitrary constant $c _ {j} \gt 0$ leaves $\pi _ {j}(\theta _ {j} \mid X)$ unchanged but scales $m _ {j}(X)$ by $c _ {j}$, making $\pi _ {j}(X)$ arbitrary across models of different dimensions (companion `hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`). In large samples ($n \to \infty$), Laplace's method (`hansen_2022_econometrics :: Theorem 28.1`) gives $-2\log m _ {j}(X) = \mathrm{BIC} _ {j} + O _ {p}(1)$ where $\mathrm{BIC} _ {j} = -2\ell _ {n,j}(\widehat{\theta} _ {j}) + k _ {j}\log n$, so under equal prior probabilities $\pi _ {j} = 1/J$, $\pi _ {j}(X) \approx \exp(-\frac{1}{2}\mathrm{BIC} _ {j})/\sum _ {i=1}^{J}\exp(-\frac{1}{2}\mathrm{BIC} _ {i})$ recovers the Smoothed BIC model-averaging weights of companion `hansen_2022_econometrics :: Definition (28.27 BIC weights and Smoothed BIC estimator)` (and Bayesian Model Averaging in Koop and Korobilis (2016), Section 2.1).

**Note.** Section 16.11 Bayesian Hypothesis Testing. Source passage: Ch_16/Ch_16.md, lines 537-553; manuscript p. 330.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Koop, G. and Korobilis, D. (2016). "Model uncertainty in Panel Vector Autoregressive models." European Economic Review 81, 115–131. · [DOI 10.1016/j.euroecorev.2015.09.006](https://doi.org/10.1016/j.euroecorev.2015.09.006)
