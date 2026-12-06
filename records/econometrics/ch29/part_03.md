[Econometrics: records](../README.md) / [`ch29`](../ch29.md) / part 3 of 6

### Definition (29.9 K-fold CV and 1se rule for Lasso)

**Depends on:** Definition (29.8 Lasso estimator)

**Statement.**
The most common selection method is minimization of K-fold cross validation (see Section 28.9). Leave-one-out CV is not typically used as it is computationally expensive. Many programs set the default number of folds as $K=10$, though some authors use $K=5$, while others recommend $K=20$.

K-fold cross validation is an estimator of out-of-sample mean squared forecast error. Therefore penalty selection by minimization of the K-fold criterion is aimed to select models with good forecast accuracy, but not necessarily for other purposes such as accurate inference.

Conventionally, the value of $\lambda$ selected by CV is the value which minimizes the CV criterion. Another popular choice is called the "1se" rule, which is the $\lambda$ which yields the most parsimonious model for $\lambda$ values within one standard error of the minimum. The idea is to select a model similar but more parsimonious than the CV-minimizing choice.

**Note (addendum).** Mathematical completion: Partition $\lbrace1, \dots, n\rbrace = \bigsqcup _ {k=1}^{K} A _ {k}$ ($2 \le K \le n$, $n _ {k} = \vert A _ {k}\vert \ge 1$). Because $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) = \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} + \lambda\Vert\beta\Vert _ {1}$ scales the least-squares sum with sample size, training on $A _ {-k} := \lbrace1, \dots, n\rbrace \setminus A _ {k}$ of size $n - n _ {k}$ parameterizes the penalty on the sample-size-invariant mean scale $\widetilde{\lambda} = \lambda/n$ (minimizing $(n - n _ {k})^{-1}\Vert 𝒀 _ {-k} - 𝑿 _ {-k}\beta\Vert _ {2}^{2} + \widetilde{\lambda}\Vert\beta\Vert _ {1}$, as in `glmnet`) to yield $\widehat{\beta}^{(-k)}(\widetilde{\lambda})$, fold MSE $\ell _ {k}(\widetilde{\lambda}) := n _ {k}^{-1}\sum _ {i \in A _ {k}}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta}^{(-k)}(\widetilde{\lambda}))^{2}$, and $\overline{\mathop{\mathrm{CV}}\nolimits}(\widetilde{\lambda}) := K^{-1}\sum _ {k=1}^{K}\ell _ {k}(\widetilde{\lambda})$. Over a finite penalty grid $\widetilde{\Lambda}$, let $\widetilde{\lambda} _ {\min} := \mathop{\mathrm{argmin}}\nolimits _ {\widetilde{\lambda} \in \widetilde{\Lambda}}\overline{\mathop{\mathrm{CV}}\nolimits}(\widetilde{\lambda})$ and $\widehat{\mathop{\mathrm{se}}\nolimits}(\widetilde{\lambda} _ {\min}) := \bigl((K(K - 1))^{-1}\sum _ {k=1}^{K}(\ell _ {k}(\widetilde{\lambda} _ {\min}) - \overline{\mathop{\mathrm{CV}}\nolimits}(\widetilde{\lambda} _ {\min}))^{2}\bigr)^{1/2}$; the `1se` rule selects $\widetilde{\lambda} _ {1\mathrm{se}} := \max\lbrace\widetilde{\lambda} \in \widetilde{\Lambda} : \overline{\mathop{\mathrm{CV}}\nolimits}(\widetilde{\lambda}) \le \overline{\mathop{\mathrm{CV}}\nolimits}(\widetilde{\lambda} _ {\min}) + \widehat{\mathop{\mathrm{se}}\nolimits}(\widetilde{\lambda} _ {\min})\rbrace$. Chetverikov, Liao, and Chernozhukov (2021, Theorem 2.1) prove that $K$-fold CV Lasso attains near-oracle prediction and $\ell _ {2}$ rates up to $\log^{7/8} n$ factors, whereas CV-optimal penalties generally include some noise variables ($ℙ[\widehat{S} \supsetneq S _ {0}] \gt 0$) and do not remove regularization bias for post-selection inference.

**Note.** Section 29.9 Lasso Penalty Selection. Source passage: Ch_29/Ch_29.md, lines 392-396; manuscript p. 933.

**Note (references).** (1) Chetverikov, Denis, Zhipeng Liao, and Victor Chernozhukov (2021): “On cross-validated Lasso in high dimensions,” *Annals of Statistics*, 49, 1300-1317. · [DOI 10.1214/20-aos2000](https://doi.org/10.1214/20-aos2000)

---

### Procedure (29.10 modified LARS algorithm for Lasso path)

**Depends on:** Definition (29.8 Lasso estimator)

**Statement.**
For this a computationally appropriate method is the modified LARS algorithm. (LARS stands for **least angle regression**.)

The LARS algorithm produces a path of coefficients starting at the origin and ending at least squares. The sequence corresponds to the sequence of constraints $\tau$ which can be calculated by the absolute sum of the coefficients, but neither these values (nor $\lambda$ ) are used by the algorithm. The steps are as follows.

1. Start with all coefficients equal to zero.
2. Find $X _ {j}$ most correlated with $Y$.
3. Increase $\beta _ {j}$ in the direction of correlation.
    (a) Compute residuals along the way.
    (b) Stop when some other $X _ {\ell}$ has the same correlation with the residual as $X _ {j}$.
    (c) If a non-zero coefficient hits zero, drop from the active set of variables and recompute the joint least squares direction.
4. Increase ( $\beta _ {j}, \beta _ {\ell}$ ) in their joint least squares direction until some other $X _ {m}$ has the same correlation with the residual.
5. Repeat until all predictors are in model.

**Note (addendum).** Mathematical completion: Equivalence between the modified LARS path and the exact Lasso path $\lambda \mapsto \widehat{\beta} _ {\mathrm{Lasso}}(\lambda)$ (Efron, Hastie, Johnstone, and Tibshirani (2004, Theorem 1)) requires: (1) centered, equal-norm regressors ($𝟏 _ {n}^{\prime}𝑿 _ {j} = 0$, $\Vert 𝑿 _ {j}\Vert _ {2} = 1$, so "correlation" with the residual $\widehat{𝒆}(\lambda) = 𝒀 - 𝑿\widehat{\beta}(\lambda)$ means signed inner product $𝑿 _ {j}^{\prime}\widehat{𝒆}(\lambda){}$) and columns in general position so the active submatrix $𝑿 _ {𝒜}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {𝒜}) = \vert 𝒜\vert$ and variables enter/leave one at a time; (2) on each open knot interval $(\lambda _ {m+1}, \lambda _ {m})$ where the signed active set $(𝒜, s _ {𝒜})$ ($s _ {𝒜} = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {𝒜}(\lambda)) \in \lbrace\pm 1\rbrace^{\vert 𝒜\vert}$) is constant, differentiating the active KKT identity $2𝑿 _ {𝒜}^{\prime}(𝒀 - 𝑿 _ {𝒜}\widehat{\beta} _ {𝒜}(\lambda)) = \lambda s _ {𝒜}$ gives the constant equiangular velocity $\frac{d\widehat{\beta} _ {𝒜}(\lambda)}{d(-\lambda)} = \frac{1}{2}(𝑿 _ {𝒜}^{\prime}𝑿 _ {𝒜})^{-1}s _ {𝒜}$, along which every $j \in 𝒜$ maintains $\vert 𝑿 _ {j}^{\prime}\widehat{𝒆}(\lambda)\vert = \lambda/2$ until the first hit time where either an inactive $X _ {\ell}$ ($\ell \notin 𝒜$) reaches $\vert 𝑿 _ {\ell}^{\prime}\widehat{𝒆}(\lambda)\vert = \lambda/2$ (Step 3(b)) or an active $\widehat{\beta} _ {j}(\lambda)$ ($j \in 𝒜$) hits ${0}$ (Step 3(c), the critical Lasso sign-consistency drop step without which pure LARS violates $s _ {j} = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {j}){}$); and (3) when $p \gt n$, Step 5 terminates once $\vert 𝒜\vert = \mathop{\mathrm{rank}}\nolimits(𝑿) \le n$ (at a $\text{minimum-}\ell _ {1}$ least-squares interpolant) rather than entering all $p$ predictors.

**Note.** The text notes that this modified LARS algorithm produces the Lasso path, omitting the algebraic demonstration. Section 29.10 Lasso Computation. Source passage: Ch_29/Ch_29.md, lines 405-416; manuscript p. 934.

**Note (references).** (1) Efron, Bradley, Trevor Hastie, Iain Johnstone, and Robert Tibshirani (2004): “Least angle regression,” *The Annals of Statistics*, 32, 407-499. · [DOI 10.1214/009053604000000067](https://doi.org/10.1214/009053604000000067)

---

### Definition (29.11 sparse high-dimensional projection model)

**Depends on:** Definition (29.3 high-dimensional regression)

**Statement.**
The current distribution theory of Lasso estimation is challenging and mostly focused on convergence rates. The results are derived under **sparsity** or **approximate sparsity** conditions, the former restricting the number of non-zero coefficients, and the second restricting how a sparse model can approximate a general parameterization. In this section we provide a basic convergence rate for the Lasso estimator $\widehat{\beta} _ {\text {Lasso }}$ under a mild moment bound on the errors and a sparsity assumption on the coefficients.

The model is the high-dimensional projection framework:

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \qquad (29.11)
    \end{aligned}
$$

where $X$ is $p \times 1$ with $p \gt\gt n$. The true coefficient vector $\beta$ is assumed to be **sparse** in the sense that only a subset of the elements of $\beta$ are non-zero.

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[X e] = 0$ in (29.11) requires $𝔼\vert X _ {j}e\vert \lt \infty$ for all $j = 1, \dots, p$ (e.g., $\max _ {1 \le j \le p}𝔼[X _ {j}^{2}] \lt \infty$ and $𝔼[e^{2}] \lt \infty$). In the population, $\beta$ is uniquely identified by (29.11) whenever $𝔼[XX^{\prime}] \gt 0$ (even if $p \gt n$ makes the sample Gram matrix $𝑸 _ {n} = n^{-1}𝑿^{\prime}𝑿$ rank-deficient of rank at most $n$), or over $s$-sparse vectors $\lbrace b \in ℝ^{p} : \Vert b\Vert _ {0} \le s\rbrace$ whenever every $2s \times 2s$ principal submatrix of $𝔼[XX^{\prime}]$ is positive definite (cf. Wainwright (2019, Theorem 7.8)).

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 426-437; manuscript p. 934.

**Note (references).** (1) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

---

### Definition (29.11 Lasso regression fit)

**Depends on:** Definition (29.8 Lasso estimator)

**Statement.**
For some $\lambda$ let $\widehat{\beta} _ {\text {Lasso }}$ be the Lasso estimator which minimizes $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$. Define the scaled design matrix $𝑸 _ {n}=n^{-1} 𝑿^{\prime} 𝑿$ and the **regression fit**

$$
    \left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)^{\prime} 𝑸 _ {n}\left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)\right)^{2} . \qquad (29.12)
$$

**Note (addendum).** Mathematical completion: Because $𝑸 _ {n} = n^{-1}𝑿^{\prime}𝑿 \ge 0$ is symmetric positive semidefinite, $b \mapsto (b^{\prime}𝑸 _ {n}b)^{1/2} = n^{-1/2}\Vert 𝑿b\Vert _ {2}$ defines the empirical $L^{2}(ℙ _ {n})$ design seminorm on $ℝ^{p}$ (a norm iff $\mathop{\mathrm{rank}}\nolimits(𝑿) = p$). Crucially, since $𝑿\widehat{\beta} _ {\mathrm{Lasso}}$ is uniquely determined for every ${\lambda \gt 0}$ even when $\widehat{\beta} _ {\mathrm{Lasso}}$ is non-unique (`Definition (29.8 Lasso estimator)`), the in-sample prediction error (29.12) takes the exact same value across all minimizers $\widehat{\beta} _ {\mathrm{Lasso}} \in \mathop{\mathrm{argmin}}\nolimits _ {\beta}\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$.

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 439-443; manuscript p. 935.

---

### Definition (29.11 restricted eigenvalue cone)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Definition (29.11 sparse high-dimensional projection model)

**Statement.**
Partition $\beta=\left(\beta _ {0}, \beta _ {1}\right)$ where the elements of $\beta _ {0}$ are all 0 and the elements of $\beta _ {1}$ are non-zero. (This partition is a theoretical device and unknown to the econometrician.) Let $b=\left(b _ {0}, b _ {1}\right) \in ℝ^{p}$ be partitioned conformably. Define the cone $B=\left\lbrace b \in ℝ^{p}:\left\Vert b _ {0}\right\Vert _ {1} \leq 3\left\Vert b _ {1}\right\Vert _ {1}\right\rbrace$. This is the set of vectors $b$ such that the sub-vector $b _ {0}$ is not "too large" relative to the sub-vector $b _ {1}$.

**Note (addendum).** Mathematical completion: Writing $S := \mathop{\mathrm{supp}}\nolimits(\beta) = \lbrace j : \beta _ {j} \ne 0\rbrace$ ($\vert S\vert = \Vert\beta\Vert _ {0}$) and $S^{c} := \lbrace1, \dots, p\rbrace \setminus S$, the set $B = \lbrace b \in ℝ^{p} : \Vert b _ {S^{c}}\Vert _ {1} \le 3\Vert b _ {S}\Vert _ {1}\rbrace$ ($ℂ _ {3}(S)$ in Wainwright (2019, Definition 7.12)) is a closed, symmetric, positively and negatively homogeneous cone ($t B = B$ for all $t \ne 0$, with $0 \in B$), but is *not* convex whenever $S \ne \emptyset$ and $S^{c} \ne \emptyset$: for $p = 3$, $S = \lbrace2\rbrace$, $S^{c} = \lbrace1, 3\rbrace$, $u = (3, 1, 0)^{\prime} \in B$ and $v = (3, -1, 0)^{\prime} \in B$ satisfy $\Vert u _ {S^{c}}\Vert _ {1} = 3 = 3\Vert u _ {S}\Vert _ {1}$ and $\Vert v _ {S^{c}}\Vert _ {1} = 3 = 3\Vert v _ {S}\Vert _ {1}$, yet $u + v = (6, 0, 0)^{\prime}$ has $\Vert(u + v) _ {S^{c}}\Vert _ {1} = 6 \gt 0 = 3\Vert(u + v) _ {S}\Vert _ {1}$, so $u + v \notin B$. Note also that if $\beta = 0$ ($S = \emptyset$), then $\Vert b _ {1}\Vert _ {1} = 0$ forces $B = \lbrace0\rbrace$.

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 450-450; manuscript p. 935.

**Note (references).** (1) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

---

### Assumption 29.1

**Depends on:** Definition (29.11 Lasso regression fit), Definition (29.11 restricted eigenvalue cone)

**Regime.** Asymptotic as n -> infinity; scaled design matrix Q_n = n^{-1} X'X restricted to cone B.

**Statement.**
**Assumption 29.1 Restricted Eigenvalue Condition (REC)**
With probability approaching 1 as $n \rightarrow \infty$

$$
    \min _ {b \in B} \frac{b^{\prime} 𝑸 _ {n} b}{b^{\prime} b} \geq c^{2}\gt0 . \qquad (29.13)
$$

**Note (addendum).** Mathematical completion: Because $0 \in B$ makes the Rayleigh quotient $b^{\prime}𝑸 _ {n}b/(b^{\prime}b) = 0/0$ undefined at $b = 0$, read the minimum in (29.13) over $b \in B \setminus \lbrace0\rbrace$, or equivalently write the zero-safe homogeneous inequality $b^{\prime}𝑸 _ {n}b \ge c^{2}\Vert b\Vert _ {2}^{2}$ for all $b \in B$ as in Wainwright (2019, Definition 7.12) (which also remains vacuously true when $\beta = 0$ makes $B = \lbrace0\rbrace$; when $B \ne \lbrace0\rbrace$, continuity on the compact intersection $B \cap \lbrace b \in ℝ^{p} : \Vert b\Vert _ {2} = 1\rbrace$ ensures the minimum is attained). Note that (29.13) is defined relative to $S = \mathop{\mathrm{supp}}\nolimits(\beta)$, whereas Bickel, Ritov, and Tsybakov (2009, Section 3) impose it uniformly over all $S \subset \lbrace1, \dots, p\rbrace$ with $\vert S\vert \le s$; for i.i.d. Gaussian rows $X _ {i} \sim \mathrm{N}(0, \Sigma)$ with $\lambda _ {\min}(\Sigma) \ge \kappa _ {0} \gt 0$, $\max _ {j}\Sigma _ {jj} \le \rho^{2} \lt \infty$, and $s(\log p)/n \to 0$, Raskutti, Wainwright, and Yu (2010, Theorem 1) (Wainwright (2019, Theorem 7.16)) prove this uniform RE condition holds w.p.a. 1 (extended to sub-Gaussian designs by Rudelson and Zhou (2013, Theorem 1)). A strictly weaker design condition sufficient for the prediction and $\ell _ {1}$ bounds (29.15)–(29.16) is the Compatibility Condition $b^{\prime}𝑸 _ {n}b \ge c _ {\mathrm{comp}}^{2}\Vert b _ {1}\Vert _ {1}^{2}/\Vert\beta\Vert _ {0}$ for all $b \in B$ (van de Geer and Bühlmann (2009, Section 2)).

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 452-457; manuscript p. 935.

**Note (references).** (1) Bickel, Peter J., Ya’acov Ritov, and Alexandre B. Tsybakov (2009): “Simultaneous analysis of Lasso and Dantzig selector,” *The Annals of Statistics*, 37, 1705-1732. · [DOI 10.1214/08-aos620](https://doi.org/10.1214/08-aos620) (2) Raskutti, Garvesh, Martin J. Wainwright, and Bin Yu (2010): “Restricted eigenvalue properties for correlated Gaussian designs,” *Journal of Machine Learning Research*, 11, 2241-2259. · No DOI, ISBN or JSTOR identifier found. (3) Rudelson, Mark and Shuheng Zhou (2013): “Reconstruction from anisotropic random measurements,” *IEEE Transactions on Information Theory*, 59, 3434-3447. · [DOI 10.1109/tit.2013.2243201](https://doi.org/10.1109/tit.2013.2243201) (4) van de Geer, Sara A. and Peter Bühlmann (2009): “On the conditions used to prove oracle results for the Lasso,” *Electronic Journal of Statistics*, 3, 1360-1392. · [DOI 10.1214/09-ejs506](https://doi.org/10.1214/09-ejs506) (5) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/SparseAssumptions.lean#L38-L46)

---

### Theorem 29.3

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (29.4 p-norm additivity), Result (29.4 Holder inequality), Result (29.4 Minkowski inequality), Result (29.4 1-norm bound via 2-norm and 0-norm), Definition (29.8 Lasso estimator), Definition (29.11 sparse high-dimensional projection model), Definition (29.11 Lasso regression fit), Definition (29.11 restricted eigenvalue cone), Assumption 29.1, Result (Boole's Inequality (Union Bound) B.24), Result (Jensen's Inequality B.27), Result (Gaussian Tail Inequality (Chernoff Bound) B.39)

**Regime.** High-dimensional projection model (29.11) with p > 1, standardized regressors n^{-1} X_j'X_j = 1, conditional Gaussian errors e &#124; X ~ N(0, sigma^2(X)) with sigma^2(x) <= sigma-bar^2 < infinity, lambda = C sqrt(n log p) for large C; inherited: Assumption 29.1.

**Delivers.** Finite-sample high-probability convergence rate bounds for the Lasso regression fit, 1-norm error, and 2-norm error.

**Statement.**
**Theorem 29.3** Suppose model (29.11) holds with $p\gt1$ and Assumption 29.1 holds. Assume that each regressor has been standardized so that $n^{-1} 𝑿 _ {j}^{\prime} 𝑿 _ {j}=1$ before applying the Lasso. Suppose $e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}(X)\right)$ where $\sigma^{2}(x) \leq \bar{\sigma}^{2}\lt\infty$. For some $C$ sufficiently large set

$$
    \lambda=C \sqrt{n \log p} . \qquad (29.14)
$$

Then there is $D\lt\infty$ such that with probability arbitrarily close to 1,

$$
    \begin{gathered}
    \left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)^{\prime} 𝑸 _ {n}\left(\widehat{\beta} _ {\text {Lasso }}-\beta\right) \leq D\Vert\beta\Vert _ {0} \frac{\log p}{n},  \qquad (29.15)
    \end{gathered}
$$

$$
    \begin{gathered}
    \left\Vert\widehat{\beta} _ {\text {Lasso }}-\beta\right\Vert _ {1} \leq D\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}}, \qquad (29.16)
    \end{gathered}
$$

and

$$
    \left\Vert\widehat{\beta} _ {\text {Lasso }}-\beta\right\Vert _ {2} \leq D\Vert\beta\Vert _ {0}^{1 / 2} \sqrt{\frac{\log p}{n}} . \qquad (29.17)
$$

**Referenced equations:**

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {1}\Vert b\Vert _ {\infty} . \qquad (29.2)
$$

$$
    \Vert a+b\Vert _ {p} \leq\Vert a\Vert _ {p}+\Vert b\Vert _ {p} . \qquad (29.3)
$$

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace \leq\Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1 / 2} . \qquad (29.4)
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \qquad (29.11)
    \end{aligned}
$$

$$
    ℙ[A \cup B] \leq ℙ[A]+ℙ[B] . \qquad (\text{B.24})
$$

$$
    ℙ[X\gt t] \leq \exp \left(-\frac{t^{2}}{2}\right) . \qquad (\text{B.39})
$$

**Proof.**
Define $V _ {n j}=n^{-1} \sum _ {i=1}^{n} X _ {j i}^{2} \sigma^{2}\left(X _ {i}\right)$. The normality assumption implies that for each $j,\left(n V _ {n j}\right)^{-1 / 2} 𝑿 _ {j}^{\prime} 𝒆 \sim \mathrm{N}(0,1)$. The Gaussian Tail inequality (B.39) implies that for any $x$

$$
    ℙ\left[\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt x\right] \leq 2 \exp \left(-\frac{x^{2}}{2}\right) . \qquad (29.29)
$$

By Boole's inequality (B.24), (29.29), Jensen's inequality, $V _ {n j} \leq \bar{\sigma}^{2}$, and (29.14),

$$
    \begin{aligned}
    ℙ\left[\left.\left\Vert\frac{1}{n} 𝑿^{\prime} 𝒆\right\Vert _ {\infty}\gt\frac{\lambda}{4 n} \right\rvert\thinspace 𝑿\right] & =ℙ\left[\left.\max _ {1 \leq j \leq p}\left\vert\frac{1}{n} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 n} \right\rvert\thinspace 𝑿\right] \cr
    & =ℙ\left[\left.\bigcup _ {1 \leq j \leq p}\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 \sqrt{n V _ {n j}}} \right\rvert\thinspace 𝑿\right] \cr
    & \leq \sum _ {j=1}^{p} ℙ\left[\left.\left\vert\frac{1}{\sqrt{n V _ {n j}}} 𝑿 _ {j}^{\prime} 𝒆\right\vert\gt\frac{\lambda}{4 \sqrt{n V _ {n j}}} \right\rvert\thinspace 𝑿\right] \cr
    & \leq \sum _ {j=1}^{p} 2 \exp \left(-\frac{\lambda^{2}}{16 n V _ {n j}}\right) \cr
    & \leq 2 p \exp \left(-\frac{C^{2}}{16 \bar{\sigma}^{2}} \log p\right) \cr
    & =2 p^{1-C^{2} / 16 \bar{\sigma}^{2}} . \qquad (29.30)
    \end{aligned}
$$

Since $p\gt1$ this can be made arbitrarily small by selecting $C$ sufficiently large. This shows that

$$
    \left\Vert\frac{1}{n} 𝑿^{\prime} 𝒆\right\Vert _ {\infty} \leq \frac{\lambda}{4 n} \qquad (29.31)
$$

holds with arbitrarily large probability. The remainder of the proof is algebraic, based on manipulations of the estimation criterion function, conditional on the event (29.31).

Since $\widehat{\beta}$ minimizes $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ it satisfies $\mathop{\mathrm{SSE}}\nolimits _ {1}(\widehat{\beta}, \lambda) \leq \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ or

$$
    (𝒀-𝑿 \widehat{\beta})^{\prime}(𝒀-𝑿 \widehat{\beta})+\lambda\Vert\widehat{\beta}\Vert _ {1} \leq 𝒆^{\prime} 𝒆+\lambda\Vert\beta\Vert _ {1} .
$$

Writing out the left side, dividing by $n$, and re-arranging and defining $R _ {n}=(\widehat{\beta}-\beta)^{\prime} 𝑸 _ {n}(\widehat{\beta}-\beta)$, this implies

$$
    \begin{aligned}
    R _ {n}+\frac{\lambda}{n}\Vert\widehat{\beta}\Vert _ {1} & \leq \frac{2}{n} 𝒆^{\prime} 𝑿(\widehat{\beta}-\beta)+\frac{\lambda}{n}\Vert\beta\Vert _ {1} \cr
    & \leq 2\left\Vert\frac{1}{n} 𝑿^{\prime} 𝒆\right\Vert _ {\infty}\Vert\widehat{\beta}-\beta\Vert _ {1}+\frac{\lambda}{n}\Vert\beta\Vert _ {1} \cr
    & \leq \frac{\lambda}{2 n}\Vert\widehat{\beta}-\beta\Vert _ {1}+\frac{\lambda}{n}\Vert\beta\Vert _ {1} .
    \end{aligned}
$$

The second inequality is Hölder's (29.2) and the third holds by (29.31).

Partition $\widehat{\beta}=\left(\widehat{\beta} _ {0}, \widehat{\beta} _ {1}\right)$ conformably with $\beta=\left(\beta _ {0}, \beta _ {1}\right)$. Using the additivity property of the 1-norm and the fact $\beta _ {0}=0$, the above expression implies

$$
    \begin{aligned}
    R _ {n}+\frac{\lambda}{2 n}\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} & \leq \frac{\lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1}+\frac{\lambda}{n}\left(\left\Vert\beta _ {1}\right\Vert _ {1}-\left\Vert\widehat{\beta} _ {1}\right\Vert _ {1}\right) \cr
    & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \qquad (29.32)
    \end{aligned}
$$

the second inequality using the fact $\Vert\beta\Vert _ {1} \leq\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1}+\left\Vert\widehat{\beta} _ {1}\right\Vert _ {1}$ which follows from (29.3).

An implication of (29.32) is $\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} \leq 3\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1}$. Thus $\widehat{\beta}-\beta \in B$. A consequence is that we can apply Assumption 29.1 to obtain

$$
    R _ {n}=(\widehat{\beta}-\beta)^{\prime} 𝑸 _ {n}(\widehat{\beta}-\beta) \geq c^{2}\Vert\widehat{\beta}-\beta\Vert _ {2}^{2} . \qquad (29.33)
$$

This is the only (but key) point in the proof where Assumption 29.1 is used.

Together with (29.32), (29.33) implies

$$
    \begin{aligned}
    c^{2}\Vert\widehat{\beta}-\beta\Vert _ {2}^{2} & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \cr
    & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}^{1 / 2} \cr
    & \leq \frac{3 \lambda}{2 n}\Vert\widehat{\beta}-\beta\Vert _ {2}\Vert\beta\Vert _ {0}^{1 / 2} .
    \end{aligned}
$$

The second inequality is (29.4). The third is $\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2} \leq\Vert\widehat{\beta}-\beta\Vert _ {2}$ and $\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}=\left\Vert\beta _ {1}\right\Vert _ {0}=\Vert\beta\Vert _ {0}$. Rearranging and using (29.14) we obtain

$$
    \Vert\widehat{\beta}-\beta\Vert _ {2} \leq \frac{3 \lambda}{2 c^{2} n}\Vert\beta\Vert _ {0}^{1 / 2}=\frac{3 C}{2 c^{2}}\Vert\beta\Vert _ {0}^{1 / 2} \sqrt{\frac{\log p}{n}}
$$

which is (29.17) with $D=3 C / 2 c^{2}$.
(29.32), (29.4), (29.17) and (29.14) imply

$$
    \begin{aligned}
    R _ {n}+\frac{\lambda}{2 n}\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} & \leq \frac{3 \lambda}{2 n}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}^{1 / 2} \cr
    & \leq \frac{3 \lambda}{2 n}\Vert\widehat{\beta}-\beta\Vert _ {2}\Vert\beta\Vert _ {0}^{1 / 2} \cr
    & \leq \frac{9 C}{4 c^{2}} \frac{\lambda}{n}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}}  \qquad (29.34)\cr
    & =\frac{9 C^{2}}{4 c^{2}}\Vert\beta\Vert _ {0} \frac{\log p}{n} .
    \end{aligned}
$$

This implies (29.15) with $D=9 C^{2} / 4 c^{2}$.

Equation (29.34) also implies

$$
    \left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1} \leq \frac{9 C}{2 c^{2}}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}} .
$$

Using (29.4) and (29.17)

$$
    \left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \leq\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {2}\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {0}^{1 / 2} \leq\Vert\widehat{\beta}-\beta\Vert _ {2}\Vert\beta\Vert _ {0}^{1 / 2} \leq \frac{3 C}{2 c^{2}}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}} .
$$

Hence

$$
    \Vert\widehat{\beta}-\beta\Vert _ {1}=\left\Vert\widehat{\beta} _ {0}-\beta _ {0}\right\Vert _ {1}+\left\Vert\widehat{\beta} _ {1}-\beta _ {1}\right\Vert _ {1} \leq \frac{6 C}{c^{2}}\Vert\beta\Vert _ {0} \sqrt{\frac{\log p}{n}}
$$

which is (29.16) with $D=6 C / c^{2}$.

**Note (addendum).** Mathematical completion (audit of Gaussian tail constant in (29.30), implicit hypotheses, and sub-Gaussian / slow-rate / selection extensions): Four points make the statement and proof completely formal: (1) *Implicit hypotheses*: Conditional normality $(nV _ {nj})^{-1/2}𝑿 _ {j}^{\prime}𝒆 \mid 𝑿 \sim \mathrm{N}(0, 1)$ requires cross-sectional conditional independence of $(e _ {1}, \dots, e _ {n})$ given $𝑿$ (e.g., independent observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, which with $e _ {i} \mid X _ {i} \sim \mathrm{N}(0, \sigma^{2}(X _ {i}))$ and $𝔼\Vert X _ {i}\Vert _ {2}^{2} \lt \infty$ also implies (29.11)); if $V _ {n j} = 0$ for some $j$ (allowed since only $\sigma^{2}(x) \le \bar{\sigma}^{2}$ is assumed), then $𝑿 _ {j}^{\prime}𝒆 = 0$ a.s. given $𝑿$, so $ℙ[\vert n^{-1}𝑿 _ {j}^{\prime}𝒆\vert \gt \lambda/(4n) \mid 𝑿] = 0$ without dividing by $\sqrt{nV _ {nj}}$ (and if $\bar{\sigma}^{2} = 0$, $𝒆 = 0$ a.s. makes (29.31) hold with probability ${1}$ for any ${\lambda \gt 0}$). (2) *Exponent arithmetic in (29.30) and support step in line 1068*: Substituting $x = \lambda/(4\sqrt{nV _ {nj}})$ into (29.29) $ℙ[\vert Z\vert \gt x] \le 2\exp(-x^{2}/2)$ gives $-\frac{x^{2}}{2} = -\frac{\lambda^{2}}{32nV _ {nj}}$ (with denominator ${32}$, rather than ${16}$ as printed in line 1007); using $V _ {nj} = n^{-1}\sum _ {i=1}^{n}X _ {ji}^{2}\sigma^{2}(X _ {i}) \le \bar{\sigma}^{2}(n^{-1}𝑿 _ {j}^{\prime}𝑿 _ {j}) = \bar{\sigma}^{2}$ and monotonicity of $v \mapsto \exp(-\lambda^{2}/(32nv))$ (note Jensen's inequality is not used) yields $ℙ[\Vert n^{-1}𝑿^{\prime}𝒆\Vert _ {\infty} \gt \lambda/(4n) \mid 𝑿] \le 2p\exp(-(C^{2}/(32\bar{\sigma}^{2}))\log p) = 2p^{1-C^{2}/(32\bar{\sigma}^{2})}$, and taking expectations via $ℙ[E] = 𝔼[ℙ[E \mid 𝑿]]$ makes this unconditionally $\le \varepsilon$ whenever $C \ge 4\bar{\sigma}\sqrt{2(1 + \log(2/\varepsilon)/\log p)}$. In line 1068, read $\Vert\widehat{\beta} _ {1} - \beta _ {1}\Vert _ {0} \le \dim(\beta _ {1}) = \Vert\beta _ {1}\Vert _ {0} = \Vert\beta\Vert _ {0}$ (an inequality, since $\widehat{\beta} _ {1,j} = \beta _ {1,j}$ can occur; if $\Vert\beta\Vert _ {0} = 0$, (29.32) directly forces $\widehat{\beta} _ {\mathrm{Lasso}} = 0 = \beta$). Intersecting (29.31) with the `Assumption 29.1` event gives (29.15)–(29.17) simultaneously with $D = \max\lbrace9C^{2}/(4c^{2}), 6C/c^{2}, 3C/(2c^{2})\rbrace$ (Bickel, Ritov, and Tsybakov (2009, Theorem 7.2); Wainwright (2019, Theorem 7.13) and Wainwright (2019, Theorem 7.20)). (3) *Sub-Gaussian errors and design-free slow rate*: Normality relaxes immediately to conditional $\bar{\sigma}$-sub-Gaussianity $𝔼[\exp(te _ {i}) \mid X _ {i}] \le \exp(t^{2}\bar{\sigma}^{2}/2)$ ($t \in ℝ$), which yields the identical Chernoff bound (29.29) and expected maximum $𝔼[\Vert n^{-1}𝑿^{\prime}𝒆\Vert _ {\infty} \mid 𝑿] \le \bar{\sigma}\sqrt{2(\log(2p))/n}$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.5)); moreover, even *without* `Assumption 29.1` or sparsity, on event (29.31) the basic inequality yields the slow prediction rate $R _ {n} \le (6\lambda/n)\Vert\beta\Vert _ {1} = 6C\Vert\beta\Vert _ {1}\sqrt{(\log p)/n}$ (Wainwright (2019, Theorem 7.20) part (a)), whereas dropping `Assumption 29.1` falsifies (29.16)–(29.17) under collinearity (`Exercise 29.7`). (4) *Exact sign/support recovery*: `Assumption 29.1` suffices for $\ell _ {2}\text{/}\ell _ {1}$ estimation but *not* for exact variable selection $ℙ[\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{Lasso}}) = \mathop{\mathrm{sgn}}\nolimits(\beta)] \to 1$, which is guaranteed by the Mutual Incoherence / Irrepresentable Condition $\max _ {j \in S^{c}}\Vert(𝑿 _ {S}^{\prime}𝑿 _ {S})^{-1}𝑿 _ {S}^{\prime}𝑿 _ {j}\Vert _ {1} \le 1 - \alpha \lt 1$ plus beta-min $\min _ {j \in S}\vert\beta _ {j}\vert \gg \sqrt{(\log p)/n}$ (Zhao and Yu (2006, Theorem 1); Wainwright (2019, Theorem 7.21)); the necessary condition (Zhao and Yu (2006)) is only the weak sign-irrepresentable condition $\vert(𝑿 _ {S}^{\prime}𝑿 _ {S})^{-1}𝑿 _ {S}^{\prime}𝑿 _ {j} \cdot \mathop{\mathrm{sgn}}\nolimits(\beta _ {S})\vert \le 1$ for $j \in S^{c}$, with no margin.

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 463-487; proof lines 994-1106; manuscript p. 936.

**Note (references).** (1) Bickel, Peter J., Ya’acov Ritov, and Alexandre B. Tsybakov (2009): “Simultaneous analysis of Lasso and Dantzig selector,” *The Annals of Statistics*, 37, 1705-1732. · [DOI 10.1214/08-aos620](https://doi.org/10.1214/08-aos620) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771) (4) Zhao, Peng and Bin Yu (2006): “On model selection consistency of Lasso,” *Journal of Machine Learning Research*, 7, 2541-2563. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/LassoRates.lean#L95-L211)

---

### Definition (29.12 best sparse approximation and error)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Definition (29.11 sparse high-dimensional projection model), Definition (29.11 Lasso regression fit)

**Statement.**
Once again take the high-dimensional regression model (29.11) but do not assume that $\beta$ necessarily has a sparse structure. Instead, view a sparse model as an approximation. For each integer $K\gt0$ let $B _ {K}=$ $\left\lbrace b \in ℝ^{p}:\Vert b\Vert _ {0}=K\right\rbrace$ be the set of vectors with $K$ non-zero elements. Define the best sparse approximation

$$
    \beta _ {K}=\underset{b \in B _ {K}}{\mathop{\mathrm{argmin}}\nolimits}\left\Vert 𝑸 _ {n}(\beta-b)\right\Vert _ {\infty}
$$

with associated approximation error

$$
    r _ {K}=\left\Vert 𝑸 _ {n}\left(\beta-\beta _ {K}\right)\right\Vert _ {\infty} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \qquad (29.11)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For $1 \le K \le p$, the $\text{exact-}K$ set $B _ {K} = \lbrace b \in ℝ^{p} : \Vert b\Vert _ {0} = K\rbrace$ is *not* closed in $ℝ^{p}$, so $\mathop{\mathrm{argmin}}\nolimits _ {b \in B _ {K}} \Vert 𝑸 _ {n}(\beta - b)\Vert _ {\infty}$ can fail to exist when $\Vert\beta\Vert _ {0} \lt K$ (for example, if $p = 2$, $𝑸 _ {n} = 𝑰 _ {2}$, $\beta = (1, 0)^{\prime}$, and $K = 2$, then $\inf _ {b \in B _ {2}}\Vert\beta - b\Vert _ {\infty} = 0$ is approached along $b = (1, \varepsilon)^{\prime}$ as ${\varepsilon \downarrow 0}$ but never attained on $B _ {2}$ since $b _ {2} \ne 0$). Replacing $B _ {K}$ by its closure $\overline{B} _ {K} := \lbrace b \in ℝ^{p} : \Vert b\Vert _ {0} \le K\rbrace$—a finite union of $\binom{p}{K}$ coordinate subspaces $ℝ^{S}$ ($\vert S\vert = K$)—guarantees that an attained minimizer $\beta _ {K} \in \overline{B} _ {K}$ always exists (as the best of $\binom{p}{K}$ feasible polyhedral linear programs $\min _ {\mathop{\mathrm{supp}}\nolimits(b) \subseteq S}\Vert 𝑸 _ {n}(\beta - b)\Vert _ {\infty}$) and ensures $r _ {K}$ is monotonically nonincreasing in $K$. Note also that Belloni, Chen, Chernozhukov, and Hansen (2012, Condition ASM) measure approximate sparsity in the $L^{2}(ℙ _ {n})$ regression norm $\min _ {\Vert b\Vert _ {0} \le K}((\beta - b)^{\prime}𝑸 _ {n}(\beta - b))^{1/2}$ rather than the normal-equation $\ell _ {\infty}$ residual $\Vert 𝑸 _ {n}(\beta - b)\Vert _ {\infty}$.

**Note.** Section 29.12 Approximate Sparsity. Source passage: Ch_29/Ch_29.md, lines 505-515; manuscript p. 937.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626)

---

### Assumption 29.2

**Depends on:** Definition (29.12 best sparse approximation and error)

**Regime.** High-dimensional projection model; sparse approximation error sequence r_K decaying at polynomial rate O(K^{-s}) with s > 1.

**Statement.**
**Assumption 29.2 Approximate Sparsity**. For some $s\gt1, r _ {K}=O\left(K^{-s}\right)$.

**Note (addendum).** Mathematical completion: Because $𝑸 _ {n} = n^{-1}𝑿^{\prime}𝑿$ is random in random-design regression, interpret $r _ {K} = O(K^{-s})$ ($s \gt 1$) as a uniform stochastic bound $r _ {K} \le C K^{-s}$ for all $1 \le K \le p$ on an event of probability approaching ${1}$ as $n \to \infty$ (with $\overline{B} _ {K} = \lbrace\Vert b\Vert _ {0} \le K\rbrace$). Under the additional prediction-norm bias bound $(\beta - \beta _ {K})^{\prime}𝑸 _ {n}(\beta - \beta _ {K}) \le CK^{-2s}$ (needed because $r _ {K} = O(K^{-s})$ bounds only the sup-norm $r _ {K} = \Vert 𝑸 _ {n}(\beta - \beta _ {K})\Vert _ {\infty}$, and the book states no rate), balancing the $K$-sparse estimation variance $K(\log p)/n$ against this squared approximation bias $K^{-2s}$ at the oracle truncation $K^{\ast} \asymp (n/\log p)^{1/(2s+1)}$ yields the approximate-sparsity regression-fit rate $((\log p)/n)^{2s/(2s+1)}$ (Belloni, Chen, Chernozhukov, and Hansen (2012, Theorem 1); cf. Wainwright (2019, Theorem 7.19) for $\ell _ {q}$-ball oracle inequalities), which converges to the exact-sparsity rate $(\log p)/n$ as $s \to \infty$.

**Note.** Section 29.12 Approximate Sparsity. Source passage: Ch_29/Ch_29.md, lines 517-517; manuscript p. 937.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626) (2) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/SparseAssumptions.lean#L56-L65)

---

### Definition (29.13 Elastic Net estimator)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Definition (29.5 ridge regression estimator), Definition (29.8 Lasso estimator)

**Statement.**
The difference between Lasso and ridge regression is that the Lasso uses the 1-norm penalty while ridge uses the 2-norm penalty. Since both procedures have advantages it seems reasonable that further improvements may be obtained by a compromise. Taking a weighted average of the penalties we obtain the **Elastic Net** criterion

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta, \lambda, \alpha)=(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda\left(\alpha\Vert\beta\Vert _ {2}^{2}+(1-\alpha)\Vert\beta\Vert _ {1}\right)
$$

with weight ${0 \leq \alpha \leq 1}$. This includes Lasso $(\alpha=0)$ and ridge regression $(\alpha=1)$ as special cases. For small but positive $\alpha$ the constraint sets are similar to "rounded" versions of the Lasso constraint sets.

Typically the parameters $(\alpha, \lambda)$ are selected by joint minimization of the K-fold cross-validation criterion. Since the elastic net penalty is linear-quadratic the solution is computationally similar to Lasso.

**Note (addendum).** Mathematical completion: For every ${\lambda \gt 0}$ and $\alpha \in (0, 1]$, the Elastic Net objective $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits(\beta, \lambda, \alpha) = \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} + \lambda\alpha\Vert\beta\Vert _ {2}^{2} + \lambda(1 - \alpha)\Vert\beta\Vert _ {1}$ is ${2\lambda\alpha}$-strongly convex and coercive on $ℝ^{p}$ ($\mathop{\mathrm{SSE}}\nolimits(\beta _ {1}) + \mathop{\mathrm{SSE}}\nolimits(\beta _ {2}) - 2\mathop{\mathrm{SSE}}\nolimits((\beta _ {1} + \beta _ {2})/2) \ge \frac{1}{2}\lambda\alpha\Vert\beta _ {1} - \beta _ {2}\Vert _ {2}^{2}$), so—unlike pure Lasso ($\alpha = 0$)—it possesses a *unique* global minimizer $\widehat{\beta} _ {\mathrm{EN}}$ for every $(𝒀, 𝑿) \in ℝ^{n} \times ℝ^{n \times p}$ even when $p \gt n$ and columns of $𝑿$ are collinear, and can select more than $n$ active regressors by reformulating as a Lasso on the $(n + p) \times p$ augmented design $(𝑿^{\prime}, \sqrt{\lambda\alpha}\thinspace 𝑰 _ {p})^{\prime}$ (`Exercise 29.4`). Moreover, it enjoys the *grouping effect* (Zou and Hastie (2005, Theorem 1)): if $\Vert 𝑿 _ {j}\Vert _ {2} = \Vert 𝑿 _ {\ell}\Vert _ {2} = 1$ with sample correlation $\rho _ {j\ell} = 𝑿 _ {j}^{\prime}𝑿 _ {\ell}$, then whenever $\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{EN},j}) = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{EN},\ell})$ (and unconditionally at $\rho _ {j\ell} = 1$), $\vert\widehat{\beta} _ {\mathrm{EN},j} - \widehat{\beta} _ {\mathrm{EN},\ell}\vert \le \frac{\Vert 𝒀\Vert _ {2}}{\lambda\alpha}\sqrt{2(1 - \rho _ {j\ell})}$, forcing identical coefficients $\widehat{\beta} _ {\mathrm{EN},j} = \widehat{\beta} _ {\mathrm{EN},\ell}$ for duplicate columns.

**Note.** Section 29.13 Elastic Net. Source passage: Ch_29/Ch_29.md, lines 527-535; manuscript p. 938.

**Note (references).** (1) Zou, Hui and Trevor Hastie (2005): “Regularization and variable selection via the elastic net,” *Journal of the Royal Statistical Society, Series B*, 67, 301-320. · [DOI 10.1111/j.1467-9868.2005.00503.x](https://doi.org/10.1111/j.1467-9868.2005.00503.x)

---

### Definition (29.14 Post-Lasso estimator)

**Depends on:** Definition (29.8 Lasso estimator)

**Statement.**
The Lasso estimator $\widehat{\beta} _ {\text {Lasso }}$ simultaneously selects variables and shrinks coefficients. Shrinkage introduces bias into estimation. This bias can be reduced by applying least squares after Lasso selection. This is known as the **Post-Lasso** estimator.

The procedure takes two steps. First, estimate the model $Y=X^{\prime} \beta+e$ by Lasso. Let $X _ {S}$ denote the variables in $X$ which have non-zero coefficients in $\widehat{\beta} _ {\text {Lasso }}$. Let $\beta _ {S}$ denote the corresponding coefficients in $\beta$. Second, the coefficient $\beta _ {S}$ is estimated by least squares, thus $\widehat{\beta} _ {S}=\left(𝑿 _ {S}^{\prime} 𝑿 _ {S}\right)^{-1}\left(𝑿 _ {S}^{\prime} 𝒀\right)$. This is the Post-Lasso least squares estimator. Belloni and Chernozhukov (2013) provide conditions under which the post-Lasso estimator has the same convergence rates as the Lasso estimator.

**Note (addendum).** Mathematical completion: Two edge cases are needed for finite-sample well-posedness of $\widehat{\beta} _ {S} = (𝑿 _ {S}^{\prime}𝑿 _ {S})^{-1}𝑿 _ {S}^{\prime}𝒀$ (with $\widehat{\beta} _ {S^{c}} = 0$): (1) if $S = \emptyset$ ($\widehat{\beta} _ {\mathrm{Lasso}} = 0$, which occurs iff $\Vert2𝑿^{\prime}𝒀\Vert _ {\infty} \le \lambda$), set $\widehat{\beta} _ {\mathrm{Post\text{-}Lasso}} = 0$; (2) if $p \gt n$ and $\widehat{\beta} _ {\mathrm{Lasso}}$ is non-unique, an arbitrary interior point of $ℳ(\lambda)$ can have linearly dependent active columns $𝑿 _ {S}$, whereas every extreme-point Lasso solution (and the unique solution when columns of $𝑿$ are in general position, Tibshirani (2013, Lemma 3)) satisfies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {S}) = \vert S\vert \le \min(n, p)$ so $𝑿 _ {S}^{\prime}𝑿 _ {S} \gt 0$ is invertible (otherwise replace $(𝑿 _ {S}^{\prime}𝑿 _ {S})^{-1}𝑿 _ {S}^{\prime}$ by $𝑿 _ {S}^{\dagger}$). Belloni and Chernozhukov (2013, Theorem 2) prove that under Restricted/Sparse Eigenvalues (`Assumption 29.1`) and bounded sparse maximum eigenvalues of $𝑸 _ {n}$ (which control false positives via $\vert\widehat{S} \setminus S _ {0}\vert = O _ {p}(\Vert\beta\Vert _ {0}){}$), Post-Lasso eliminates $\ell _ {1}$-shrinkage bias on $\widehat{S}$ and attains the oracle rate $(\widehat{\beta} _ {\mathrm{PL}} - \beta)^{\prime}𝑸 _ {n}(\widehat{\beta} _ {\mathrm{PL}} - \beta) = O _ {p}((\Vert\beta\Vert _ {0} + \vert\widehat{S} \setminus S _ {0}\vert)(\log p)/n) = O _ {p}(\Vert\beta\Vert _ {0}(\log p)/n)$, with strictly smaller bias when $\widehat{S} \supseteq S _ {0}$.

**Note.** Section 29.14 Post-Lasso. Source passage: Ch_29/Ch_29.md, lines 541-543; manuscript p. 938.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov (2013): “Least squares after model selection in high-dimensional sparse models,” *Bernoulli*, 19, 521-547. · [DOI 10.3150/11-bej410](https://doi.org/10.3150/11-bej410) (2) Tibshirani, Ryan J. (2013): “The lasso problem and uniqueness,” *Electronic Journal of Statistics*, 7, 1456-1490. · [DOI 10.1214/13-EJS815](https://doi.org/10.1214/13-EJS815)

---

[Previous part](part_02.md) · [Next part](part_04.md)
