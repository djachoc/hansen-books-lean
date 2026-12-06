[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.12

**Depends on:** Definition (7.10 plug-in parameter transformation), Definition (7.11 asymptotic standard error), Definition (7.13 conventional asymptotic confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.12** Consider the model

$$
    \begin{aligned}
    Y & =\alpha+\beta X+e \cr
    𝔼[e] & =0 \cr
    𝔼[X e] & =0
    \end{aligned}
$$

with both $Y$ and $X$ scalar. Assuming ${\alpha\gt0}$ and ${\beta\lt0}$ suppose the parameter of interest is the area under the regression curve (e.g. consumer surplus), which is $A=-\alpha^{2} / 2 \beta$.

Let $\widehat{\theta}=(\widehat{\alpha}, \widehat{\beta})^{\prime}$ be the least squares estimators of $\theta=(\alpha, \beta)^{\prime}$ so that $\sqrt{n}(\widehat{\theta}-\theta) \rightarrow _ {d} N\left(0, 𝑽 _ {\theta}\right)$ and let $\widehat{𝑽} _ {\theta}$ be a standard estimator for $𝑽 _ {\theta}$.

(a) Given the above, describe an estimator of $A$.

(b) Construct an asymptotic $1-\eta$ confidence interval for $A$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\eta \in (0, 1)$, consistent covariance estimation $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$, and nondegenerate transformed asymptotic variance $\nabla A(\theta)'𝑽 _ {\theta}\nabla A(\theta) \gt 0$ (`Assumption 7.4`; note ${\beta \lt 0}$ ensures $\widehat{\beta} \ne 0$ w.p.a. 1).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1457-1473; manuscript p. 191-192.
