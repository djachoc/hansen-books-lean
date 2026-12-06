[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.19 split-sample and cross-fit Lasso SSIV estimators)

**Depends on:** Definition (29.19 linear IV model with high-dimensional instruments and Lasso IV)

**Statement.**
The paper discusses alternative formulations. One is obtained by split-sample estimation as in Angrist and Krueger (1995) (see Section 12.14). Divide the sample randomly into two independent halves $A$ and $B$. Use $A$ to estimate the reduce form equations by Lasso. Then use $B$ to estimate the structural coefficient $\beta$. Specifically, using sample $A$ construct the Lasso coefficient estimate matrix $\widehat{\Gamma} _ {\text {Lasso, } A}$. Combine this with sample $B$ to create the predicted values $\widehat{𝑿} _ {\text {Lasso }, B}=𝒁 _ {B} \widehat{\Gamma} _ {\text {Lasso }, A}$. Finally, using $B$ construct the estimator

$$
    \widehat{\beta} _ {\text {Lasso }, B}=\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝑿 _ {B}\right)^{-1}\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝒀 _ {B}\right) .
$$

We can reverse the procedure. Use $B$ to estimate the reduced form coefficient matrix $\widehat{\Gamma} _ {\text {Lasso, } B}$ by Lasso and use $A$ to estimate the structural coefficient, thus $\widehat{𝑿} _ {\text {Lasso, } A}=𝒁 _ {A} \widehat{\Gamma} _ {\text {Lasso }, B}$. The moments are averaged to obtain the Lasso SSIV estimator

$$
    \widehat{\beta} _ {\text {Lasso-SSIV }}=\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝑿 _ {B}+\widehat{𝑿} _ {\text {Lasso }, A}^{\prime} 𝑿 _ {A}\right)^{-1}\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝒀 _ {B}+\widehat{𝑿} _ {\text {Lasso }, A}^{\prime} 𝒀 _ {A}\right) .
$$

In later work (see Section 29.22) the authors describe $\widehat{\beta} _ {\text {Lasso }, B}$ as a "sample split" and $\widehat{\beta} _ {\text {Lasso-SSIV }}$ as a "cross-fit" estimator.

**Note (addendum).** Mathematical completion: Given a random partition $\lbrace1, \dots, n\rbrace = A \sqcup B$ drawn independently of $\lbrace(Y _ {i}, X _ {i}, Z _ {i})\rbrace _ {i=1}^{n}$ with $\vert A\vert = \lfloor n/2 \rfloor$ and $\vert B\vert = n - \vert A\vert$, well-posedness of $\widehat{\beta} _ {\mathrm{Lasso},B}$ requires $\det(\widehat{𝑿} _ {\mathrm{Lasso},B}^{\prime}𝑿 _ {B}) \ne 0$, while $\widehat{\beta} _ {\mathrm{Lasso\text{-}SSIV}}$ requires only $\det(\widehat{𝑿} _ {\mathrm{Lasso},B}^{\prime}𝑿 _ {B} + \widehat{𝑿} _ {\mathrm{Lasso},A}^{\prime}𝑿 _ {A}) \ne 0$ (both holding w.p.a. 1 under `Theorem 29.4` since $n^{-1}(\widehat{𝑿} _ {\mathrm{Lasso},B}^{\prime}𝑿 _ {B} + \widehat{𝑿} _ {\mathrm{Lasso},A}^{\prime}𝑿 _ {A}) \xrightarrow{p} 𝑸 \gt 0$). Whereas the one-way split-sample estimator $\widehat{\beta} _ {\mathrm{Lasso},B}$ uses only $\vert B\vert \approx n/2$ second-stage observations and has asymptotic variance $2n^{-1}𝑸^{-1}\Omega 𝑸^{-1}$, pooling the two cross-fitted moment equations in $\widehat{\beta} _ {\mathrm{Lasso\text{-}SSIV}}$ recovers the full-sample optimal-IV asymptotic variance $n^{-1}𝑸^{-1}\Omega 𝑸^{-1}$ (`Theorem 29.4`, an early $K = 2$ instance of DML2 in Chernozhukov et al. (2018, Definition 3.2)).

**Note.** Section 29.19 Lasso IV. Source passage: Ch_29/Ch_29.md, lines 723-735; manuscript p. 944-945.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1995): “Split sample instrumental variables estimates of the return to schooling,” *Journal of Business and Economic Statistics*, 13, 225-235. · [DOI 10.1080/07350015.1995.10524597](https://doi.org/10.1080/07350015.1995.10524597) (2) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)
