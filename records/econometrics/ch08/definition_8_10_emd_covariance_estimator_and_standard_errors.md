[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.10 EMD covariance estimator and standard errors)

**Depends on:** Definition (8.8 efficient minimum distance estimator), Definition (8.7 CLS covariance estimator and standard errors)

**Statement.**
The asymptotic covariance matrix (8.26) may be estimated by replacing $𝑽 _ {\beta}$ with a consistent estimator. It is best to construct the variance estimate using $\widetilde{\beta} _ {\text {emd }}$. The EMD residuals are $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {emd }}$. Using these we can estimate the matrix $\Omega=𝔼\left[X X^{\prime} e^{2}\right]$ by

$$
    \widetilde{\Omega}=\frac{1}{n-k+q} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}^{2} .
$$

Following the formula for CLS we recommend an adjusted degrees of freedom. Given $\widetilde{\Omega}$ the moment estimator of $𝑽 _ {\beta}$ is $\widetilde{𝑽} _ {\beta}=\widehat{𝑸} _ {X X}^{-1} \widetilde{\Omega} \widehat{𝑸} _ {X X}^{-1}$. Given this, we construct the variance estimator

$$
    \widetilde{𝑽} _ {\beta, \text { emd }}=\widetilde{𝑽} _ {\beta}-\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} . \qquad (8.35)
$$

A standard error for $h^{\prime} \widetilde{\beta}$ is then

$$
    s\left(h^{\prime} \widetilde{\beta}\right)=\left(n^{-1} h^{\prime} \widetilde{𝑽} _ {\beta, \text { emd }} h\right)^{1 / 2} . \qquad (8.36)
$$

**Referenced equations:**

$$
    𝑽 _ {\beta, \mathrm{emd}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (8.26)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (8.35)–(8.36) requires $n - k + q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and invertibility of $𝑹^{\prime}\widetilde{𝑽} _ {\beta}𝑹$ (which holds w.p.a. 1 under `Assumption 7.2`, `Assumption 8.1`, ${\Omega \gt 0}$, and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$). Whenever $\widetilde{𝑽} _ {\beta} \ge 0$ and $𝑹^{\prime}\widetilde{𝑽} _ {\beta}𝑹 \gt 0$, defining the oblique projection $\widetilde{𝑷} := 𝑰 _ {k} - \widetilde{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widetilde{𝑽} _ {\beta}𝑹)^{-1}𝑹^{\prime}$ gives the exact symmetric factorization $\widetilde{𝑽} _ {\beta,\mathrm{emd}} = \widetilde{𝑷}\widetilde{𝑽} _ {\beta}\widetilde{𝑷}^{\prime} \ge 0$, ensuring $h^{\prime}\widetilde{𝑽} _ {\beta,\mathrm{emd}}h \ge 0$ in every sample (with $s(h^{\prime}\widetilde{\beta} _ {\mathrm{emd}}) \gt 0$ w.p.a. 1 when ${\Omega \gt 0}$ and $h \notin \mathop{\mathrm{col}}\nolimits(𝑹)$, whereas $h \in \mathop{\mathrm{col}}\nolimits(𝑹)$ forces $\widetilde{𝑷}^{\prime}h = 0$ and $s(h^{\prime}\widetilde{\beta} _ {\mathrm{emd}}) = 0$). By `Theorem 8.9`, $\widetilde{\beta} _ {\mathrm{emd}} \xrightarrow{p} \beta$, so the fourth-moment bound of `Theorem 7.6` with $\frac{n}{n - k + q} \to 1$ yields $\widetilde{\Omega} \xrightarrow{p} \Omega$, $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $\widetilde{𝑽} _ {\beta,\mathrm{emd}} \xrightarrow{p} 𝑽 _ {\beta,\mathrm{emd}}$.

**Note.** Section 8.10 Variance and Standard Error Estimation. Source passage: Ch_08/Ch_08.md, lines 615-631; manuscript p. 208.
