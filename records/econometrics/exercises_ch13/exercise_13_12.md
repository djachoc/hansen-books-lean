[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.12

**Depends on:** Definition 13.1, Definition (13.16 nonlinearly constrained GMM estimator), Definition (13.19 GMM distance statistic), Definition (13.14 GMM Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.12** In the linear model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ the GMM criterion function for $\beta$ is

$$
    J(\beta)=\frac{1}{n}(𝒀-𝑿 \beta)^{\prime} 𝑿 \widehat{\Omega}^{-1} 𝑿^{\prime}(𝒀-𝑿 \beta) \qquad (13.29)
$$

where $\widehat{\Omega}=n^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2}, \widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}$ are the OLS residuals, and $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀$ is least squares. The GMM estimator of $\beta$ subject to the restriction $r(\beta)=0$ is

$$
    \widetilde{\beta}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J _ {n}(\beta) .
$$

The GMM test statistic (the distance statistic) of the hypothesis $r(\beta)=0$ is

$$
    D=J(\widetilde{\beta})=\min _ {r(\beta)=0} J(\beta) . \qquad (13.30)
$$

(a) Show that you can rewrite $J(\beta)$ in (13.29) as

$$
    J(\beta)=n(\beta-\widehat{\beta})^{\prime} \widehat{𝑽} _ {\beta}^{-1}(\beta-\widehat{\beta})
$$

and thus $\widetilde{\beta}$ is the same as the minimum distance estimator.
(b) Show that under linear hypotheses the distance statistic $D$ in (13.30) equals the Wald statistic.

**Note (printed slip).** The display defining the constrained estimator $\widetilde{\beta}$ writes the criterion as $J _ {n}(\beta)$; read $J(\beta)$ as defined in (13.29).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($\widehat{𝑸} _ {XX} := n^{-1}𝑿^{\prime}𝑿 \gt 0$), $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{e} _ {i}^{2} \gt 0$, and $\lbrace b \in ℝ^{k} : r(b) = 0\rbrace \ne \emptyset$; in part (a) take $\widehat{𝑽} _ {\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1}$ (the HC0 estimator (7.19), equal here to (13.11)), and in part (b) assume $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ and evaluate the Wald statistic using the same $\widehat{𝑽} _ {\beta}$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1061-1084; manuscript p. 438.
