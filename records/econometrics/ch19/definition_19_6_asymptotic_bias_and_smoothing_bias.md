[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.6 asymptotic bias and smoothing bias)

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator)

**Statement.**
We call the terms $h^{2} B _ {\mathrm{nw}}(x)$ and $h^{2} B _ {\mathrm{LL}}(x)$ the **asymptotic bias** of the estimators.

Theorem 19.1 shows that the asymptotic bias of the Nadaraya-Watson and local linear estimators is proportional to the squared bandwidth $h^{2}$ (the degree of smoothing) and to the functions $B _ {\mathrm{nw}}(x)$ and $B _ {\mathrm{LL}}(x)$. The asymptotic bias of the local linear estimator depends on the curvature (second derivative) of the CEF function $m(x)$ similarly to the asymptotic bias of the kernel density estimator in Theorem 17.1 of *Probability and Statistics for Economists*. When $m^{\prime \prime}(x)\lt0$ then $\widehat{m} _ {\mathrm{LL}}(x)$ is downwards biased. When $m^{\prime \prime}(x)\gt0$ then $\widehat{m} _ {\mathrm{LL}}(x)$ is upwards biased. Local averaging smooths $m(x)$, inducing bias, and this bias is increasing in the level of curvature of $m(x)$. This is called **smoothing bias**.

**Note.** Refers to the leading bias functions $B _ {\mathrm{nw}}(x)$ and $B _ {\mathrm{LL}}(x)$ characterized in Theorem 19.1. Section 19.6 Asymptotic Bias. Source passage: Ch_19/Ch_19.md, lines 235-237; manuscript p. 677.
