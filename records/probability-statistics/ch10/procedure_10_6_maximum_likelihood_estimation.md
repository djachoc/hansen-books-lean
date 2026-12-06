[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.6 maximum likelihood estimation)

**Depends on:** Definition 10.5, Theorem 10.1

**Statement.**
To find the MLE we take the following steps:

1. Construct $f(x \mid \theta)$ as a function of $x$ and $\theta$.
2. Take the logarithm $\log f(x \mid \theta)$.
3. Evaluate at $x=X _ {i}$ and sum over $i: \ell _ {n}(\theta)=\sum _ {i=1}^{n} \log f\left(X _ {i} \mid \theta\right)$.
4. If possible, solve the first order condition (F.O.C.) to find the maximum.
5. Check the second order condition (S.O.C.) to verify that it is a maximum.
6. If solving the F.O.C. is not possible use numerical methods to maximize $\ell _ {n}(\theta)$.

**Note (addendum).** Mathematical completion: Steps 4 and 5 ($\nabla \ell _ {n}(\widehat{\theta}) = 0$ and negative-definite $\nabla^{2}\ell _ {n}(\widehat{\theta}) \lt 0$, i.e., $ℋ _ {n}(\widehat{\theta}) \gt 0$) certify only a strict *local* interior maximum on $\mathop{\mathrm{int}}\nolimits(\Theta)$. To establish that a candidate is the global MLE over $\Theta$, one must also compare all roots of the F.O.C. when $\ell _ {n}$ is multi-modal (as in the Cauchy location model of `Exercise 10.4` and van der Vaart (1998, Example 5.50)), check boundary values on $\partial\Theta$ and asymptotic behavior as $\Vert\theta\Vert \to \infty$, and inspect points where $\ell _ {n}$ is discontinuous or non-differentiable (`Example (10.6 uniform upper endpoint)` and `Example (10.6 double exponential location)`). Conversely, if $\Theta$ is convex and $\ell _ {n}$ is globally strictly concave on $\Theta$ (as in canonical exponential families and probit/logit/Poisson models, cf. `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)` and `hansen_2022_econometrics :: Result (26.11 global concavity of Poisson log-likelihood)`), any interior root of $\nabla\ell _ {n}(\widehat{\theta}) = 0$ is automatically the unique global maximizer on $\Theta$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 246-253; manuscript p. 197.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
