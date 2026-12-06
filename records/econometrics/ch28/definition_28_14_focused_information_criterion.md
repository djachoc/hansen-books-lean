[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.14 Focused Information Criterion)

**Depends on:** none

**Statement.**
Claeskens and Hjort (2003) introduced the **Focused Information Criterion (FIC)** as an estimator of the MSE of a scalar parameter. The criterion is appropriate in correctly-specified likelihood models when one of the estimated models nests the other models. Let $f(y, \theta)$ be a parametric model density with a $K \times 1$ parameter $\theta$.

The class of models (sub-models) allowed are those defined by a set of differentiable restrictions $r(\theta)=0$. Let $\widetilde{\theta}$ be the restricted MLE which maximizes the likelihood subject to $r(\theta)=0$.

A key feature of the FIC is that it focuses on a real-valued parameter $\mu=g(\theta)$ where $g$ is some differentiable function. Claeskens and Hjort call $\mu$ the **target parameter**. The choice of $\mu$ is made by the researcher and is a critical choice. In most applications $\mu$ is the key coefficient in the application (for example, the returns to schooling in a wage regression). The unrestricted MLE for $\mu$ is $\widehat{\mu}=g(\widehat{\theta})$, the restricted MLE is $\widetilde{\mu}=g(\widetilde{\theta})$.

Estimation accuracy is measured by the MSE of the estimator of the target parameter, which is the squared bias plus the variance:

$$
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]=𝔼\left[(\widetilde{\mu}-\mu)^{2}\right]=(𝔼[\widetilde{\mu}]-\mu)^{2}+\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] .
$$

It turns out to be convenient to normalize the MSE by that of the unrestricted estimator. We define this as the **Focus**

$$
    \mathrm{F}=\mathop{\mathrm{mse}}\nolimits[\tilde{\mu}]-\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}] .
$$

The Claeskens-Hjort FIC is an estimator of F. Specifically,

$$
    \mathrm{FIC}=(\widetilde{\mu}-\widehat{\mu})^{2}-2 \widehat{𝑮}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑮}
$$

where $\widehat{𝑽} _ {\widehat{\theta}}, \widehat{𝑮}$ and $\widehat{𝑹}$ are estimators of $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}], 𝑮=\frac{\partial}{\partial \theta^{\prime}} g(\theta)$ and $𝑹=\frac{\partial}{\partial \theta^{\prime}} r(\theta)$.

In a least squares regression $𝒀=𝑿 \beta+𝒆$ with a linear restriction $𝑹^{\prime} \beta=0$ and linear parameter of interest $\mu=𝑮^{\prime} \beta$ the FIC equals

$$
    \begin{aligned}
    \mathrm{FIC} & =\left(𝑮^{\prime} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\beta}\right)^{2} \cr
    & -2 \widehat{\sigma}^{2} 𝑮^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑮 .
    \end{aligned}
$$

Computationally it may be convenient to implement the FIC using an alternative formulation. Define the adjusted focus

$$
    \mathrm{F}^{\ast}=n(\mathrm{\nobreakspace F}+2 \mathop{\mathrm{mse}}\nolimits[\widehat{\mu}])=n(\mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]+\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}]) .
$$

This adds the same quantity to all models and therefore does not alter the minimizing model. Multiplication by $n$ puts the FIC in units which are easier for reporting. The estimate of the adjusted focus is an adjusted FIC and can be written as

$$
    \begin{aligned}
    \mathrm{FIC}^{\ast} & =n(\widetilde{\mu}-\widehat{\mu})^{2}+2 n \widehat{𝑽} _ {\widetilde{\mu}}  \qquad (28.19)
    \end{aligned}
$$

$$
    \begin{aligned}
    & =n(\widetilde{\mu}-\widehat{\mu})^{2}+2 n s(\widetilde{\mu})^{2} \qquad (28.20)
    \end{aligned}
$$

where

$$
    \widehat{𝑽} _ {\widetilde{\mu}}=\widehat{𝑮}^{\prime}\left(𝑰 _ {k}-\widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}}\right) \widehat{𝑮}
$$

is an estimator of $\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]$ and $s(\widetilde{\mu})=\widehat{𝑽} _ {\widetilde{\mu}}^{1 / 2}$ is a standard error for $\widetilde{\mu}$.

This means that $\mathrm{FIC}^{\ast}$ can be easily calculated using conventional software without additional programming. The estimator $\widehat{\mu}$ can be calculated from the full model (the long regression) and the estimator $\widetilde{\mu}$ and its standard error $s(\widetilde{\mu})$ from the restricted model (the short regression). The formula (28.20) can then be applied to obtain $\mathrm{FIC}^{\ast}$.

The formula (28.19) also provides an intuitive understanding of the FIC. When we minimize $\mathrm{FIC}^{\ast}$ we are minimizing the variance of the estimator of the target parameter $\left(\widehat{𝑽} _ {\widetilde{\mu}}\right)$ while not altering the estimate $\widetilde{\mu}$ too much from the unrestricted estimate $\widehat{\mu}$.

When selecting from amongst just two models, the FIC selects the restricted model if $(\widetilde{\mu}-\widehat{\mu})^{2}+2 \widehat{𝑽} _ {\widetilde{\mu}}\lt$ 0 which is the same as $(\widetilde{\mu}-\widehat{\mu})^{2} / \widehat{𝑽} _ {\widetilde{\mu}}\lt2$. The statistic to the left of the inequality is the squared t-statistic in the restricted model for testing the hypothesis that $\mu$ equals the unrestricted estimator $\widehat{\mu}$ but ignoring the estimation error in the latter. Thus a simple implementation (when just comparing two models) is to estimate the long and short regressions, take the difference in the two estimates of the coefficient of interest, and compute a t-ratio using the standard error from the short (restricted) regression. If this t-ratio exceeds 1.4 the FIC selects the long regression estimate. If the t-ratio is smaller than 1.4 the FIC selects the short regression estimate.

**Note (printed slip).** In the least squares regression display for $\mathrm{FIC}$, the squared-bias term prints $(𝑮'𝑹(𝑹'(𝑿'𝑿)^{-1}𝑹)^{-1}𝑹'(𝑿'𝑿)^{-1}\widehat{\beta})^2$, which misplaces $(𝑿'𝑿)^{-1}$ after $𝑹'$ rather than after $𝑮'$; read $(𝑮'(𝑿'𝑿)^{-1}𝑹(𝑹'(𝑿'𝑿)^{-1}𝑹)^{-1}𝑹'\widehat{\beta})^2$.

**Note (printed slip).** In the display defining $\widehat{𝑽} _ {\widetilde{\mu}}$ after (28.20), the leading term inside the parentheses prints $𝑰 _ k$ instead of the unrestricted covariance matrix $\widehat{𝑽} _ {\widehat{\theta}}$; read $\widehat{𝑽} _ {\widetilde{\mu}}=\widehat{𝑮}'( \widehat{𝑽} _ {\widehat{\theta}}-\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹}(\widehat{𝑹}'\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹})^{-1}\widehat{𝑹}'\widehat{𝑽} _ {\widehat{\theta}})\widehat{𝑮}$.

**Note (addendum).** In the two-model comparison paragraph, the text states that FIC selects the restricted model if $(\widetilde{\mu}-\widehat{\mu})^2+2\widehat{𝑽} _ {\widetilde{\mu}}\lt0$, 'which is the same as $(\widetilde{\mu}-\widehat{\mu})^2/\widehat{𝑽} _ {\widetilde{\mu}}\lt2$', and instructs dividing $\widetilde{\mu}-\widehat{\mu}$ by the short-regression standard error. Because squares and variances are non-negative, $(\widetilde{\mu}-\widehat{\mu})^2+2\widehat{𝑽} _ {\widetilde{\mu}}\lt0$ cannot hold; comparing $\mathrm{FIC}^\ast$ of the restricted model against $\mathrm{FIC}^\ast=2n\widehat{𝑽} _ {\widehat{\mu}}$ of the unrestricted model (equivalently $\mathrm{FIC}\lt0$) yields $(\widetilde{\mu}-\widehat{\mu})^2+2\widehat{𝑽} _ {\widetilde{\mu}}\lt2\widehat{𝑽} _ {\widehat{\mu}}$, i.e. $(\widetilde{\mu}-\widehat{\mu})^2/(\widehat{𝑽} _ {\widehat{\mu}}-\widehat{𝑽} _ {\widetilde{\mu}})\lt2$, so the denominator uses $(\widehat{𝑽} _ {\widehat{\mu}}-\widehat{𝑽} _ {\widetilde{\mu}})^{1/2}$ rather than $s(\widetilde{\mu})=\widehat{𝑽} _ {\widetilde{\mu}}^{1/2}$.

**Note (addendum).** Mathematical completion: Complementing the printed-slip notes and addenda, algebraic well-posedness of $\mathrm{FIC}$ and $\mathrm{FIC}^{\ast}$ requires $g : \Theta \to ℝ$ and $r : \Theta \to ℝ^{q}$ ($1 \le q \le K$) to be $C^{1}$ near $\theta$, with conformable column-oriented derivatives $𝑮 = \frac{\partial}{\partial\theta}g(\theta) \in ℝ^{K \times 1}$ and $𝑹 = \frac{\partial}{\partial\theta}r(\theta)^{\prime} \in ℝ^{K \times q}$ (the prose prints $\frac{\partial}{\partial\theta^{\prime}}g(\theta)$ and $\frac{\partial}{\partial\theta^{\prime}}r(\theta)$, which would be $1 \times K$ and $q \times K$, incompatible with $\widehat{𝑮}^{\prime}\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹}$), together with $\widehat{𝑽} _ {\widehat{\theta}} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ so $\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹} \gt 0$ is invertible (and $\mathop{\mathrm{rank}}\nolimits(𝑿) = K, \mathop{\mathrm{rank}}\nolimits(𝑹) = q$ in the OLS display). Adding $2\widehat{𝑽} _ {\widehat{\mu}} = 2\widehat{𝑮}^{\prime}\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑮}$ to $\mathrm{FIC}$ and multiplying by $n$ yields (28.19) once $𝑰 _ {k}$ is corrected to $\widehat{𝑽} _ {\widehat{\theta}}$ in $\widehat{𝑽} _ {\widetilde{\mu}}$.

**Note.** Defines the target parameter $\mu=g(\theta)$, Focus $\mathrm{F}=\mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]-\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}]$, Claeskens-Hjort Focused Information Criterion (FIC), and rescaled criterion $\mathrm{FIC}^\ast$ in (28.19)-(28.20). Section 28.14 Focused Information Criterion. Source passage: Ch_28/Ch_28.md, lines 695-728, 734-766; manuscript p. 887-888.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2003): “The focused information criterion,” *Journal of the American Statistical Association*, 98, 900-945. · [DOI 10.1198/016214503000000819](https://doi.org/10.1198/016214503000000819)
