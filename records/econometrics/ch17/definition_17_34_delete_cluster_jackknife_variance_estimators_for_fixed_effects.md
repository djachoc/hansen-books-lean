[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.34 delete-cluster jackknife variance estimators for fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
As an alternative to asymptotic inference the delete-cluster jackknife can be used for covariance matrix calculation. In the context of fixed effects estimation the delete-cluster estimators take the form

$$
    \widehat{\beta} _ {(-i)}=\left(\sum _ {j \neq i} \dot{𝑿} _ {j}^{\prime} \dot{𝑿} _ {j}\right)^{-1}\left(\sum _ {j \neq i} \dot{𝑿} _ {j}^{\prime} \dot{𝒀} _ {j}\right)=\widehat{\beta} _ {\mathrm{fe}}-\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \dot{𝑿} _ {i}^{\prime} \widetilde{𝒆} _ {i} .
$$

where

$$
    \begin{aligned}
    & \widetilde{𝒆} _ {i}=\left(𝑰 _ {i}-\dot{𝑿} _ {i}\left(\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \dot{𝑿} _ {i}^{\prime}\right)^{-1} \widehat{𝒆} _ {i} \cr
    & \widehat{𝒆} _ {i}=\dot{𝒀} _ {i}-\dot{𝑿} _ {i} \widehat{\beta} _ {\mathrm{fe}} .
    \end{aligned}
$$

The delete-cluster jackknife estimator of the variance of $\widehat{\beta} _ {\mathrm{fe}}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }} & =\frac{N-1}{N} \sum _ {i=1}^{N}\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)\left(\widehat{\beta} _ {(-i)}-\bar{\beta}\right)^{\prime} \cr
    \bar{\beta} & =\frac{1}{N} \sum _ {i=1}^{N} \widehat{\beta} _ {(-i)} .
    \end{aligned}
$$

The delete-cluster jackknife estimator $\widehat{𝑽} _ {\widehat{\beta}}^{\text {jack }}$ is similar to the cluster-robust covariance matrix estimator.

For parameters which are functions $\widehat{\theta} _ {\mathrm{fe}}=r\left(\widehat{\beta} _ {\mathrm{fe}}\right)$ of the fixed effects estimator the delete-cluster jackknife estimator of the variance of $\widehat{\theta} _ {\mathrm{fe}}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{N-1}{N} \sum _ {i=1}^{N}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \cr
    \widehat{\theta} _ {(-i)} & =r\left(\widehat{\beta} _ {(-i)}\right) \cr
    \bar{\theta} & =\frac{1}{N} \sum _ {i=1}^{N} \widehat{\theta} _ {(-i)} .
    \end{aligned}
$$

The estimator $\widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }}$ is similar to the delta-method cluster-robust covariance matrix estimator for $\widehat{\theta}$.

**Note (addendum).** Mathematical completion: **Critical printed-formula corrections in $\widehat{\beta} _ {(-i)}$ and $\widetilde{𝒆} _ {i}$**: (1) In the first display, read dummy index $j = 1, \dots, N$ in $(\sum _ {j=1}^{N}\dot{𝑿} _ {j}^{\prime}\dot{𝑿} _ {j})^{-1}\dot{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i}$ so $i$ does not collide with the deleted cluster $i$. (2) Much more importantly, the displayed formula $\widetilde{𝒆} _ {i} = (𝑰 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}\dot{𝑿} _ {i}^{\prime})^{-1}\widehat{𝒆} _ {i}$ prints the *individual* Gram matrix $(\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}$ instead of the **full-sample** Gram matrix $(\dot{𝑿}^{\prime}\dot{𝑿})^{-1} = (\sum _ {j=1}^{N}\dot{𝑿} _ {j}^{\prime}\dot{𝑿} _ {j})^{-1}$! As printed, $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}$ is singular whenever $T _ {i} - 1 \lt k$, and even when $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, $𝑰 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}\dot{𝑿} _ {i}^{\prime}$ is an idempotent projection of rank $T _ {i} - k \lt T _ {i}$ ($k \ge 1$) and is **never invertible**! Let us prove the exact Sherman–Morrison–Woodbury leave-one-cluster-out identity (`Result (4.21 leave-one-cluster-out identities)`; Hansen (2025); MacKinnon, Nielsen and Webb (2023)): notice first that deleting individual $i$ leaves $𝑴 _ {j}$ ($j \ne i$) completely unchanged because individual fixed effects are cluster-nested! Setting $𝑸 := \sum _ {j=1}^{N}\dot{𝑿} _ {j}^{\prime}\dot{𝑿} _ {j} \gt 𝟎$ and assuming $𝑸 _ {(-i)} := 𝑸 - \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, the Woodbury matrix identity gives $𝑸 _ {(-i)}^{-1} = 𝑸^{-1} + 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}(𝑰 _ {i} - 𝑯 _ {ii})^{-1}\dot{𝑿} _ {i}𝑸^{-1}$ where $𝑯 _ {ii} := \dot{𝑿} _ {i}𝑸^{-1}\dot{𝑿} _ {i}^{\prime} \in ℝ^{T _ {i} \times T _ {i}}$ is the cluster leverage matrix (note $𝑸 _ {(-i)} \gt 𝟎 \iff 𝑰 _ {i} - 𝑯 _ {ii} \gt 𝟎$ by Schur complements!). Multiplying $𝑸 _ {(-i)}^{-1}$ by $\sum _ {j \ne i}\dot{𝑿} _ {j}^{\prime}\dot{𝒀} _ {j} = 𝑸\widehat{\beta} _ {\mathrm{fe}} - \dot{𝑿} _ {i}^{\prime}\dot{𝒀} _ {i}$ yields $\widehat{\beta} _ {(-i)} = \widehat{\beta} _ {\mathrm{fe}} + 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}(𝑰 _ {i} - 𝑯 _ {ii})^{-1}\dot{𝑿} _ {i}\widehat{\beta} _ {\mathrm{fe}} - 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}[𝑰 _ {i} + (𝑰 _ {i} - 𝑯 _ {ii})^{-1}𝑯 _ {ii}]\dot{𝒀} _ {i} = \widehat{\beta} _ {\mathrm{fe}} - 𝑸^{-1}\dot{𝑿} _ {i}^{\prime}(𝑰 _ {i} - 𝑯 _ {ii})^{-1}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\widehat{\beta} _ {\mathrm{fe}}) = \widehat{\beta} _ {\mathrm{fe}} - (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i}$ with **$\widetilde{𝒆} _ {i} = (𝑰 _ {i} - \dot{𝑿} _ {i}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿} _ {i}^{\prime})^{-1}\widehat{𝒆} _ {i}$** (using $[𝑰 _ {i} + (𝑰 _ {i} - 𝑯 _ {i i})^{-1}𝑯 _ {i i}] = (𝑰 _ {i} - 𝑯 _ {i i})^{-1}$)! Replacing $\bar{\beta}$ by $\widehat{\beta} _ {\mathrm{fe}}$ gives the uncentered jackknife $\mathrm{CR3} = \frac{N - 1}{N}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\widetilde{𝒆} _ {i}\widetilde{𝒆} _ {i}^{\prime}\dot{𝑿} _ {i})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1} \ge \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}}$, which satisfies $𝔼[\mathrm{CR3} \mid 𝑿] \ge 𝑽 _ {\mathrm{fe}}$ under cross-cluster independence (Bell and McCaffrey (2002)) and $N\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{jack}} \xrightarrow{p} 𝑽 _ {\beta}$ as $N \to \infty$ under `Assumption 17.2` or `Assumption 17.3` (and $N\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}} \xrightarrow{p} \nabla r(\beta)^{\prime}𝑽 _ {\beta}\nabla r(\beta)$ whenever $r$ is $C^{1}$ in a neighborhood of $\beta$).

**Note.** Section 17.34 Jackknife Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 1744-1780; manuscript p. 638-639.

**Note (references).** (1) Bell, Robert M. and Daniel F. McCaffrey (2002): “Bias reduction in standard errors for linear regression with multi-stage samples,” *Survey Methodology*, 28, 169-181. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2025): “Standard errors for difference-in-difference regression,” *Journal of Applied Econometrics*, 40, 291-309. · [DOI 10.1002/jae.3110](https://doi.org/10.1002/jae.3110) (3) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)
