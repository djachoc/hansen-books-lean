[Econometrics: records](../README.md) / [`ch29`](README.md)

### Procedure (29.22 Double/Debiased Machine Learning estimator)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.14 Post-Lasso estimator), Definition (29.20 high-dimensional treatment model and auxiliary reduced forms), Procedure (29.21 post-regularization Lasso estimator)

**Statement.**
The most recent contribution to inference methods for model (29.22) is the **Double/Debiased machine learning (DML)** estimator of Chernozhukov, Chetverikov, Demirer, Duflo, Hansen, Newey, and Robins (2018). Our description will focus on linear regression estimated by Lasso, though their treatment is considerably more general. This estimation method has received considerable attention among econometricians in recent years and is considered the state-of-the-art estimation method.

1. Randomly partition the sample into $K$ independent folds $A _ {k}, k=1, \ldots, K$, of roughly equal size $n / K$.
2. Write the data matrices for each fold as $\left(𝒀 _ {k}, 𝑫 _ {k}, 𝑿 _ {k}\right)$.
3. For $k=1, \ldots, K$
    (a) Use all observations except for fold $k$ to estimate the coefficients $\gamma$ and $\eta$ in (29.23) and (29.24) by Lasso or post-Lasso. Write these leave-fold-out estimators as $\widehat{\gamma} _ {-k}$ and $\widehat{\eta} _ {-k}$.
    (b) Set $\widehat{𝑽} _ {k}=𝑫 _ {k}-𝑿 _ {k} \widehat{\gamma} _ {-k}$ and $\widehat{𝑼} _ {k}=𝒀 _ {k}-𝑿 _ {k} \widehat{\eta} _ {-k}$. These are the estimated values of $V$ and $U$ for observations in the $k^{t h}$ fold using the leave-fold-out estimators.
4. Set $\widehat{\theta} _ {\mathrm{DML}}=\left(\sum _ {k=1}^{K} \mkern0mu \widehat{𝑽} _ {k}^{\prime} \widehat{𝑽} _ {k}\right)^{-1}\left(\sum _ {k=1}^{K} \mkern0mu \widehat{𝑽} _ {k}^{\prime} \widehat{𝑼} _ {k}\right)$. Equivalently, stack $\widehat{𝑽} _ {k}$ and $\widehat{𝑼} _ {k}$ into $n \times 1$ vectors $\widehat{𝑽}$ and $\widehat{𝑼}$ and set $\widehat{\theta} _ {\mathrm{DML}}=\left(\widehat{𝑽}^{\prime} \widehat{𝑽}\right)^{-1}\left(\widehat{𝑽}^{\prime} \widehat{𝑼}\right)$.
5. Construct a conventional (heteroskedastic) standard error for $\widehat{\theta} _ {\mathrm{DML}}$.

The authors call $\widehat{\theta} _ {\mathrm{DML}}$ a **cross-fit** estimator as in the $K=2$ case it performs sample splitting in both directions and is therefore fully asymptotically efficient. The estimator as described above is labeled the "DML2" estimator by the authors. An alternative they label "DML1" is $\widehat{\theta} _ {\mathrm{DML} 1}=\sum _ {k=1}^{K}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑽} _ {k}\right)^{-1}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑼} _ {k}\right)$. They are asymptotically equivalent but DML2 is preferred.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (printed slip).** The formula for $\widehat{\theta} _ {\mathrm{DML} 1}$ omits the averaging factor $K^{-1}$ before $\sum _ {k=1}^{K}$; read $\widehat{\theta} _ {\mathrm{DML} 1}=K^{-1}\sum _ {k=1}^{K}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑽} _ {k}\right)^{-1}\left(\widehat{𝑽} _ {k}^{\prime} \widehat{𝑼} _ {k}\right)$.

**Note (addendum).** Mathematical completion: Correcting $\widehat{\theta} _ {\mathrm{DML1}}$ to $K^{-1}\sum _ {k=1}^{K}(\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k})^{-1}(\widehat{𝑽} _ {k}^{\prime}\widehat{𝑼} _ {k})$ (Chernozhukov et al. (2018, Definition 3.1) and Chernozhukov et al. (2018, Definition 3.2)), assume a fixed fold count $K \ge 2$ with fold sizes $n _ {k} = \vert A _ {k}\vert \in \lbrace\lfloor n/K \rfloor, \lceil n/K \rceil\rbrace$ drawn independently of $\lbrace(Y _ {i}, D _ {i}, X _ {i})\rbrace _ {i=1}^{n}$, and note that on each training complement $A _ {-k} := \lbrace1, \dots, n\rbrace \setminus A _ {k}$ of size $n - n _ {k} \asymp \frac{K-1}{K}n$, Lasso penalty scaling uses $\lambda _ {m,-k} = C _ {m}\sqrt{(n - n _ {k})\log p}$ ($m \in \lbrace1, 2\rbrace$). Algebraically, DML2 is a convex weighted average of the fold-specific DML1 estimates, $\widehat{\theta} _ {\mathrm{DML}} = \sum _ {k=1}^{K} w _ {k}\widehat{\theta} _ {k}$ with $\widehat{\theta} _ {k} = (\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k})^{-1}(\widehat{𝑽} _ {k}^{\prime}\widehat{𝑼} _ {k})$ and $w _ {k} = (\widehat{𝑽} _ {k}^{\prime}\widehat{𝑽} _ {k})/\sum _ {\ell=1}^{K}(\widehat{𝑽} _ {\ell}^{\prime}\widehat{𝑽} _ {\ell})$, requiring only $\sum _ {k=1}^{K}\Vert\widehat{𝑽} _ {k}\Vert _ {2}^{2} \gt 0$ rather than $\Vert\widehat{𝑽} _ {k}\Vert _ {2}^{2} \gt 0$ on every fold separately, while Step 5 computes $\widehat{V} _ {\mathrm{DML}} = n^{-1}(n^{-1}\widehat{𝑽}^{\prime}\widehat{𝑽})^{-2}(n^{-1}\sum _ {k=1}^{K}\sum _ {i \in A _ {k}}\widehat{V} _ {i}^{2}(\widehat{U} _ {i} - \widehat{V} _ {i}\widehat{\theta} _ {\mathrm{DML}})^{2})$ (Chernozhukov et al. (2018, Theorem 3.2)).

**Note.** Section 29.22 Double/Debiased Machine Learning. Source passage: Ch_29/Ch_29.md, lines 907-907, 913-921; manuscript p. 949-950.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)
