<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch25.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 19 entries (19 Exercise); 19 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 25.1

**Depends on:** Definition (25.3 probit model), Definition (25.5 binary choice log-likelihood and MLE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.1** Emily estimates a probit regression setting her dependent variable to equal $Y=1$ for a purchase and $Y=0$ for no purchase. Using the same data and regressors, Jacob estimates a probit regression setting the dependent variable to equal $Y=1$ if there is no purchase and $Y=0$ for a purchase. What is the difference in their estimated slope coefficients?

**Note (addendum).** Mathematical completion (problem hypotheses): For both probit MLEs to exist uniquely as finite vectors in $ℝ^{k}$, assume the regressor matrix $𝑿 = [X _ {1}, \dots, X _ {n}]^{\prime}$ has full column rank $k$ (partitioned into a constant intercept and $k - 1$ non-constant regressors when distinguishing the intercept from slope coefficients) and the sample exhibits neither complete nor quasi-complete separation (Correia, Guimarães, and Zylkin (2026, Proposition 1)).

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 750-750; manuscript p. 826.

**Note (references).** (1) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989)

---

### Exercise 25.2

**Depends on:** Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.2** Jackson estimates a logit regression where the primary regressor is measured in dollars. Julie esitmates a logit regression with the same sample and dependent variable, but measures the primary regressor in thousands of dollars. What is the difference in the estimated slope coefficients?

**Note (addendum).** Mathematical completion (problem hypotheses): For both logit MLEs to exist uniquely in $ℝ^{k}$, assume the design matrix has full column rank $k$ (preserved under nonzero positive rescaling of the primary regressor) and the sample exhibits neither complete nor quasi-complete separation (Correia, Guimarães, and Zylkin (2026, Proposition 1)).

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 752-752; manuscript p. 827.

**Note (references).** (1) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989)

---

### Exercise 25.3

**Depends on:** Definition (25.2 response probability)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.3** Show (25.1) and (25.2).

**Referenced equations:**

$$
    e=\left\lbrace\begin{array}{cc}
    1-P(X), & \text { with probability } P(X) \cr
    -P(X), & \text { with probability } 1-P(X) .
    \end{array}\right. \qquad (25.1)
$$

$$
    \mathop{\mathrm{var}}\nolimits[e \mid X]=P(X)(1-P(X)) . \qquad (25.2)
$$

**Note.** Asks for a proof of equations (25.1) and (25.2) in Result (25.2 regression representation of binary choice). Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 754-754; manuscript p. 827.

---

### Exercise 25.4

**Depends on:** Definition (25.3 binary choice index model), Definition (25.5 binary choice log-likelihood and MLE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.4** Verify (25.5), that $\pi(Y \mid X)=G\left(Z^{\prime} \beta\right)$.

**Referenced equations:**

$$
    \pi(Y \mid X)=G\left(X^{\prime} \beta\right)^{Y}\left(1-G\left(X^{\prime} \beta\right)\right)^{1-Y}=G\left(X^{\prime} \beta\right)^{Y} G\left(-X^{\prime} \beta\right)^{1-Y}=G\left(Z^{\prime} \beta\right) \qquad (25.5)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Verification of (25.5) requires $Y \in \lbrace0, 1\rbrace$, $Z = X\mathbb{1}\lbrace Y = 1\rbrace - X\mathbb{1}\lbrace Y = 0\rbrace$, zero-symmetry $G(-u) = 1 - G(u)$ of the link function for all $u \in ℝ$, and $0 \lt G(X^{\prime}\beta) \lt 1$ (or the boundary convention $0^{0} := 1$ if $G(X^{\prime}\beta) \in \lbrace0, 1\rbrace$).

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 756-756; manuscript p. 827.

---

### Exercise 25.5

**Depends on:** Definition (25.3 logit model), Definition (25.5 log-link derivatives and inverse Mills ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.5** For the logistic distribution $\Lambda(x)=(1+\exp (-x))^{-1}$ verify that

(a) $\frac{d}{d x} \Lambda(x)=\Lambda(x)(1-\Lambda(x))$.
(b) $h _ {\text {logit }}(x)=\frac{d}{d x} \log \Lambda(x)=1-\Lambda(x)$.
(c) $H _ {\text {logit }}(x)=-\frac{d^{2}}{d x^{2}} \log \Lambda(x)=\Lambda(x)(1-\Lambda(x))$.
(d) $\left\vert H _ {\text {logit }}(x)\right\vert \leq 1$.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 758-763; manuscript p. 827.

---

### Exercise 25.6

**Depends on:** Definition (25.3 probit model), Definition (25.5 log-link derivatives and inverse Mills ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.6** For the normal distribution $\Phi(x)$ verify that

(a) $h _ {\text {probit }}(x)=\frac{d}{d x} \log \Phi(x)=\lambda(x)$ where $\lambda(x)=\phi(x) / \Phi(x)$.
(b) $H _ {\text {probit }}(x)=-\frac{d^{2}}{d x^{2}} \log \Phi(x)=\lambda(x)(x+\lambda(x))$.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 765-768; manuscript p. 827.

---

### Exercise 25.7

**Depends on:** Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.7**

(a) Verify equations (25.6) and (25.7).
(b) Verify the assertion that $H(x)\gt0$ implies that $ℋ _ {n}(\beta)\gt0$ globally in $\beta$.
(c) Verify the assertion that part (b) implies that $\ell _ {n}(\beta)$ is globally concave in $\beta$.

**Referenced equations:**

$$
    \begin{aligned}
    S _ {n}(\beta) & =\frac{\partial}{\partial \beta} \ell _ {n}(\beta)=\sum _ {i=1}^{n} Z _ {i} h\left(Z _ {i}^{\prime} \beta\right)  \qquad (25.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    ℋ _ {n}(\beta) & =-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta)=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} H\left(Z _ {i}^{\prime} \beta\right) . \qquad (25.7)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {i} \in \lbrace0, 1\rbrace$, $Z _ {i} = (2Y _ {i} - 1)X _ {i}$, and $G \in C^{2}(ℝ)$ with $G(x) \gt 0$ for all $x \in ℝ$. Crucially, in part (b), strict positivity $H(x) \gt 0$ on $ℝ$ alone guarantees only positive semidefiniteness $ℋ _ {n}(\beta) \ge 0$; strict positive definiteness $ℋ _ {n}(\beta) \gt 0$ globally on $ℝ^{k}$ (and strict concavity in part (c)) additionally requires the omitted full-rank design condition $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits([X _ {1}, \dots, X _ {n}]^{\prime}) = k$).

**Note.** Asks to verify (25.6)-(25.7) and the concavity assertions in Result (25.5 global concavity of probit and logit log-likelihoods). Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 770-774; manuscript p. 827.

---

### Exercise 25.8

**Depends on:** Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.8** Find the first-order condition for $\beta _ {0}$ from the population maximization problem (25.8).

**Referenced equations:**

$$
    \beta _ {0}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\beta) . \qquad (25.8)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Deriving an unconstrained population first-order condition at $\beta _ {0}$ from (25.8) requires assuming that $\beta _ {0}$ lies in the interior of the parameter space $B \subset ℝ^{k}$, $G \in C^{1}(ℝ)$ satisfies $0 \lt G(u) \lt 1$ and $G(-u) = 1 - G(u)$, $𝔼\vert\log G(Z^{\prime}\beta _ {0})\vert \lt \infty$, and an open neighborhood $U$ of $\beta _ {0}$ admits an integrable envelope $\sup _ {\beta \in U}\Vert Zh(Z^{\prime}\beta)\Vert \le M(Y, X)$ with $𝔼[M(Y, X)] \lt \infty$ justifying differentiation under $𝔼[\cdot]$.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 776-776; manuscript p. 827.

---

### Exercise 25.9

**Depends on:** Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.9** Find the first-order condition for the logit MLE $\widehat{\beta}^{\text {logit }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {i} \in \lbrace0, 1\rbrace$ and that a finite interior maximizer $\widehat{\beta}^{\mathrm{logit}} \in \mathop{\mathrm{int}}\nolimits(B)$ exists—on $B = ℝ^{k}$, assume $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ and absence of complete or quasi-complete sample separation (Correia, Guimarães, and Zylkin (2026, Proposition 1)) so the unconstrained score equation has a solution in $ℝ^{k}$.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 778-778; manuscript p. 827.

**Note (references).** (1) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989)

---

### Exercise 25.10

**Depends on:** Definition (25.3 probit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.10** Find the first-order condition for the probit MLE $\widehat{\beta}^{\text {probit }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {i} \in \lbrace0, 1\rbrace$ and that a finite interior maximizer $\widehat{\beta}^{\mathrm{probit}} \in \mathop{\mathrm{int}}\nolimits(B)$ exists—on $B = ℝ^{k}$, assume $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ and absence of complete or quasi-complete sample separation (Correia, Guimarães, and Zylkin (2026, Proposition 1)) so the unconstrained score equation has a solution in $ℝ^{k}$.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 780-780; manuscript p. 827.

**Note (references).** (1) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989)

---

### Exercise 25.11

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.11** Show (25.14). In the logit model show that the right hand side of (25.14) simplies to $\left(Y-\Lambda\left(X^{\prime} \beta\right)\right)^{2}$.

**Referenced equations:**

$$
    h\left(Z^{\prime} \beta\right)^{2}=\frac{g\left(X^{\prime} \beta\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}} Y+\frac{g\left(X^{\prime} \beta\right)^{2}}{\left(1-G\left(X^{\prime} \beta\right)\right)^{2}}(1-Y)=\frac{g\left(X^{\prime} \beta\right)^{2}\left(Y-G\left(X^{\prime} \beta\right)\right)^{2}}{G\left(X^{\prime} \beta\right)^{2}\left(1-G\left(X^{\prime} \beta\right)\right)^{2}} . \qquad (25.14)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y \in \lbrace0, 1\rbrace$, $Z = X\mathbb{1}\lbrace Y = 1\rbrace - X\mathbb{1}\lbrace Y = 0\rbrace$, and $G : ℝ \to (0, 1)$ is differentiable with $g = G^{\prime}$, $0 \lt G(u) \lt 1$ (so denominators in (25.14) are nonzero), and $G(-u) = 1 - G(u)$ for all $u \in ℝ$ (so $g(-u) = g(u){}$).

**Note.** Asks for a proof of Result (25.7 score square identity and logit variance formula). Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 782-782; manuscript p. 827.

---

### Exercise 25.12

**Depends on:** Definition (25.3 probit model), Result (25.2 regression representation of binary choice)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.12** Show how to use NLLS to estimate a probit model.

**Note (addendum).** Mathematical completion (problem hypotheses): For nonlinear least squares estimation and asymptotic inference in a correctly specified probit model $ℙ[Y = 1 \mid X] = \Phi(X^{\prime}\beta _ {0})$ (Chapter 23), assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with $Y _ {i} \in \lbrace0, 1\rbrace$, a compact parameter space $B \subset ℝ^{k}$ with $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$, finite moments $𝔼\Vert X\Vert^{4} \lt \infty$ (or $𝔼\Vert X\Vert^{2} \lt \infty$ using boundedness of $\phi(u)$ and $\vert u\phi(u)\vert$), and positive-definite Jacobian Gram matrix $𝔼[\phi(X^{\prime}\beta _ {0})^{2}XX^{\prime}] \gt 0$ (equivalently $𝔼[XX^{\prime}] \gt 0$ under $𝔼\Vert X\Vert^{2} \lt \infty$).

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 784-784; manuscript p. 827.

---

### Exercise 25.13

**Depends on:** Definition (25.12 IV probit model and log-likelihood)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.13** Take the endogenous probit model of Section 25.12.

(a) Verify equation (25.16).
(b) Explain why $\varepsilon$ is independent of $e _ {2}$ and $Y _ {2}$.
(c) Verify that the conditional distribution of $Y _ {1}^{\ast}$ is $\mathrm{N}\left(\mu(\theta), \sigma _ {\varepsilon}^{2}\right)$.

**Referenced equations:**

$$
    \begin{aligned}
    Y _ {1}^{\ast} & =\mu(\theta)+\varepsilon  \qquad (25.16)\cr
    \mu(\theta) & =X^{\prime} \beta _ {1}+Y _ {2} \beta _ {2}+\rho\left(Y _ {2}-X^{\prime} \gamma _ {1}-Z^{\prime} \gamma _ {2}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to joint conditional normality $(e _ {1}, e _ {2})^{\prime} \mid (X, Z) \sim \mathrm{N}(0, \Sigma)$ from Section 25.12, parts (a)–(c) require $\sigma _ {21} = \sigma _ {12}$, $\sigma _ {2}^{2} \gt 0$ (so $\rho = \sigma _ {12}/\sigma _ {2}^{2}$ is well-defined), and $\vert\sigma _ {12}\vert \lt \sigma _ {2}$ (so $\sigma _ {\varepsilon}^{2} = 1 - \sigma _ {12}^{2}/\sigma _ {2}^{2} \gt 0$ defines a nondegenerate normal law); in parts (b) and (c), read independence and the conditional distribution of $Y _ {1}^{\ast}$ as conditional on $(X, Z)$ and $(Y _ {2}, X, Z)$, respectively.

**Note.** Asks to verify steps of Result (25.12 IV probit joint density factorization). Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 786-790; manuscript p. 827.

---

### Exercise 25.14

**Depends on:** Definition (25.2 response probability), Definition (25.3 probit model), Definition (25.4 latent variable binary choice model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.14** Take the heteroskedastic nonparametric binary choice model

$$
    \begin{aligned}
    & Y^{\ast}=m(X)+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}(X)\right) \cr
    & Y=Y^{\ast} \mathbb{1}\left\lbrace Y^{\ast}\gt0\right\rbrace .
    \end{aligned}
$$

The observables are $\left\lbrace Y _ {i}, X _ {i}: i=1, \ldots, n\right\rbrace$. The functions $m(x)$ and $\sigma^{2}(x)$ are nonparametric.

(a) Find a formula for the response probability .
(b) Are $m(x)$ and $\sigma^{2}(x)$ both identified? Explain.
(c) Find a normalization which achieves identification.
(d) Given your answer to part (c), does it make sense to "allow for heteroskedasticity" in the binary choice model? Explain?

**Note (printed slip).** The third equation of the display prints $Y = Y^{\ast} \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ (a censored Tobit outcome); for the stated binary choice model and parts (a)-(d), read $Y = \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to reading $Y = \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ for the binary outcome, assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., $m : 𝒳 \to ℝ$ and $\sigma^{2} : 𝒳 \to (0, \infty)$ are Borel measurable on the support $𝒳$ of $X$, and $\sigma^{2}(x) \gt 0$ strictly (with $\sigma(x) := +\sqrt{\sigma^{2}(x)} \gt 0$) for all $x \in 𝒳$ so the conditional normal law $\mathrm{N}(0, \sigma^{2}(x))$ is nondegenerate and standardized ratios are well-defined.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 792-807; manuscript p. 828.

---

### Exercise 25.15

**Depends on:** Definition (25.3 probit model), Definition (25.5 binary choice log-likelihood and MLE), Definition (25.8 logit and probit covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.15** Use the cps09mar dataset and the subset of men. Set $Y=1$ if the individual is a member of a labor union (union=1) and $Y=0$ otherwise. Estimate a probit model as a linear function of age, education, and indicators for Black individuals and for Hispanic individuals. Report the coefficient estimates and standard errors. Interpret the results.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 809-809; manuscript p. 828.

---

### Exercise 25.16

**Depends on:** Exercise 25.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.16** Replicate the previous exercise but with the subset of women. Interpret the results.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 811-811; manuscript p. 828.

---

### Exercise 25.17

**Depends on:** Definition (25.2 response probability), Definition (25.3 probit model), Definition (25.3 linear series model), Definition (25.3 index series model), Example (25.2 marriage probability given age)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.17** Use the cps09mar dataset and the subset of women with a college degree. Set $Y=1$ if marital equals 1, 2, or 3, and set $Y=0$ otherwise. Estimate a binary choice model for $Y$ as a possibly nonlinear function of age. Describe the motivation for the model you use. Plot the estimated response probability. How do the estimates compare with those for men from Figure 25.1?

**Note (addendum).** Mathematical completion (problem hypotheses): Note when comparing estimates with Figure 25.1 that Footnote 1 of Section 25.2 defines $Y = 1$ for Figure 25.1 using `marital` ${\in \lbrace1, 2, 3, 4\rbrace}$ (including widowed individuals `marital == 4`), whereas this exercise specifies `marital` ${\in \lbrace1, 2, 3\rbrace}$ (excluding widowed individuals, which alters empirical probabilities at older ages); assume also that the chosen age basis has full column rank on the college-educated female subsample without complete or quasi-complete separation.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 813-813; manuscript p. 828.

---

### Exercise 25.18

**Depends on:** Exercise 25.17

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.18** Use the cps09mar dataset and the subset of men. Set $Y$ as in the previous question. Estimate a binary choice model for $Y$ as a possibly nonlinear function of age, a linear function of education, and including indicators for Black individuals and for Hispanic individuals. Report the coefficient estimates and standard errors. Interpret the results.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 815-815; manuscript p. 828.

---

### Exercise 25.19

**Depends on:** Exercise 25.18

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.19** Replicate the previous exercise but with the subset of women. Interpret the results.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 817-817; manuscript p. 828.
