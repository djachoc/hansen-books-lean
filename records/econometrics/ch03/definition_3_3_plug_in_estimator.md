[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.3 plug-in estimator)

**Depends on:** Definition (3.3 moment estimator)

**Statement.**
In general, many parameters of interest can be written as a function of moments of $Y$. Notationally, $\beta=g(\mu)$ and $\mu=𝔼[h(Y)]$. Here, $Y$ are the random variables, $h(Y)$ are functions (transformations) of the random variables, and $\mu$ is the expectation of these functions. $\beta$ is the parameter of interest, and is the (nonlinear) function $g(\cdot)$ of these expectations.

In this context a natural estimator of $\beta$ is obtained by replacing $\mu$ with $\widehat{\mu}$. Thus $\widehat{\beta}=g(\widehat{\mu})$. The estimator $\widehat{\beta}$ is often called a **plug-in estimator**. We also call $\widehat{\beta}$ a moment, or moment-based, estimator of $\beta$ since it is a natural extension of the moment estimator $\widehat{\mu}$.

**Note (addendum).** Mathematical completion: Let $h : ℝ^{d} \to ℝ^{m}$ be Borel measurable with $\mu = 𝔼[h(Y)] \in D _ {g}$ and let $g : D _ {g} \to ℝ^{k}$ be Borel measurable on its domain $D _ {g} \subseteq ℝ^{m}$. Crucially, even when $\mu \in D _ {g}$, the finite-sample moment vector $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i})$ need not lie in $D _ {g}$ for every realization or sample size: for OLS, $\mu = (𝑸 _ {XX}, 𝑸 _ {XY})$ lies in $D _ {g} = \lbrace 𝑨 \in ℝ^{k \times k} : \det 𝑨 \ne 0\rbrace \times ℝ^{k}$ whenever $𝑸 _ {XX} \gt 0$, yet $\widehat{𝑸} _ {XX} = n^{-1}\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime}$ is deterministically singular for all $n \lt k$ and can be singular with positive probability for any finite $n \ge k$ when $X$ has discrete support (e.g., Bernoulli dummy regressors). When $D _ {g}$ is open in $ℝ^{m}$, $\mu \in D _ {g}$, and $\widehat{\mu} \xrightarrow{p} \mu$, one has $ℙ[\widehat{\mu} \in D _ {g}] \to 1$ so $\widehat{\beta} = g(\widehat{\mu})$ is well-defined with probability approaching one.

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 86-88; manuscript p. 63.
