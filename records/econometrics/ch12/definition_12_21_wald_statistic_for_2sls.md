[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.21 Wald statistic for 2SLS)

**Depends on:** Definition (12.20 plug-in 2SLS estimator of nonlinear parameter), Definition (12.20 delta-method 2SLS covariance matrix estimator)

**Statement.**
As in the previous section, for a given function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ we define the parameter $\theta=r(\beta)$ and consider tests of hypotheses of the form $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$. The Wald statistic for $ℍ _ {0}$ is

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

**Note (addendum).** Mathematical completion: In the displayed formula, $\widehat{\theta}$ denotes $\widehat{\theta} _ {2\mathrm{sls}} = r(\widehat{\beta} _ {2\mathrm{sls}})$ and $\widehat{𝑽} _ {\widehat{\theta}}$ denotes the delta-method covariance estimator $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹}$ from `Definition (12.20 delta-method 2SLS covariance matrix estimator)`. Finite-sample well-posedness of $W$ requires $\det(\widehat{𝑽} _ {\theta}) \neq 0$, which necessitates $1 \le q \le k$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, and $\widehat{𝑽} _ {\beta} \gt 0$ on $\mathop{\mathrm{col}}\nolimits(\widehat{𝑹})$. Algebraically, $W$ is invariant under any nonsingular *affine* reparametrization $\widetilde{r}(\beta) := 𝑨r(\beta) + c$, $\widetilde{\theta} _ {0} := 𝑨\theta _ {0} + c$ ($𝑨 \in \mathrm{GL} _ {q}(ℝ){}$), since $\widetilde{\widehat{𝑹}} = \widehat{𝑹}𝑨^{\prime}$ cancels $𝑨$ in $(𝑨\widehat{𝑽} _ {\theta}𝑨^{\prime})^{-1}$; however, for *nonlinear* diffeomorphisms $\phi$ ($ℍ _ {0} : \phi(r(\beta)) = \phi(\theta _ {0})$, e.g. testing $\beta _ {1}/\beta _ {2} = 1$ versus $\beta _ {1} - \beta _ {2} = 0$), finite-sample values of $W$ are *not* invariant (Gregory and Veall (1985, Section 2)), though all locally diffeomorphic formulations share the same first-order $\chi _ {q}^{2}$ null limit (`Theorem 12.6`).

**Note.** Section 12.21 Hypothesis Tests. Source passage: Ch_12/Ch_12.md, lines 1319-1323; manuscript p. 358.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221)
