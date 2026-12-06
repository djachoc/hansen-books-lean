<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch29.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 6 entries (6 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (29.5 ridge dual geometry in R2)

**Depends on:** Definition (29.5 ridge regression estimator), Result (29.5 dual constrained ridge minimization)

**Statement.**
*[Figure 29.1: image not reproduced; see manuscript p. 926.]*
Figure 29.1: Ridge Regression Dual Minimization Solution

To visualize the constraint problem see Figure 29.1 which plots an example in $\mathbb{R}^{2}$. The constraint set $\beta^{\prime} \beta \leq \tau$ is displayed as the ball about the origin and the contour sets of the sum of squared errors are displayed as ellipses. The least squares estimator is the center of the ellipses, while the ridge regression estimator is the point on the circle where the contour is tangent. This shrinks the least squares coefficient towards the zero vector. Unlike the Stein estimator, however, it does not shrink along the line segment connecting least squares with the origin, rather it shrinks along a trajectory determined by the degree of correlation between the variables. This trajectory is displayed with the dashed lines, marked as "Ridge path". This is the sequence of ridge regression coefficients obtained as $\lambda$ is varied from 0 to $\infty$. When $\lambda=0$ the ridge estimator equals least squares. For small $\lambda$ the ridge estimator moves slightly towards the origin by sliding along the ridge of the contour set. As $\lambda$ increases the ridge estimator takes a more direct path towards the origin. This is unlike the Stein estimator which shrinks the least squares estimator towards the origin along the connecting line segment.

**Note (addendum).** Mathematical completion: Assuming $\boldsymbol{X}^{\prime}\boldsymbol{X} > 0$ in $\mathbb{R}^{2}$ with distinct eigenvalues $\boldsymbol{X}^{\prime}\boldsymbol{X} = \boldsymbol{H}^{\prime}\operatorname{diag}(r_{1}, r_{2})\boldsymbol{H}$ ($r_{1} > r_{2} > 0$) and $0 < \tau < \|\widehat{\beta}_{\mathrm{ols}}\|_{2}^{2}$, the SSE level sets $\{\beta \in \mathbb{R}^{2} : (\beta - \widehat{\beta}_{\mathrm{ols}})^{\prime}\boldsymbol{X}^{\prime}\boldsymbol{X}(\beta - \widehat{\beta}_{\mathrm{ols}}) = c\}$ are nondegenerate ellipses whose major ("ridge") axis aligns with the smaller-eigenvalue eigenvector $\boldsymbol{h}_{2}$. In principal-axis coordinates $\widetilde{\beta}(\lambda) := \boldsymbol{H}\widehat{\beta}_{\mathrm{ridge}}(\lambda) = \bigl(\frac{r_{1}}{r_{1} + \lambda}\widetilde{\beta}_{\mathrm{ols},1},\, \frac{r_{2}}{r_{2} + \lambda}\widetilde{\beta}_{\mathrm{ols},2}\bigr)^{\prime}$, differentiating at $\lambda = 0^{+}$ gives $\widetilde{\beta}^{\prime}(0^{+}) = -(r_{1}^{-1}\widetilde{\beta}_{\mathrm{ols},1},\, r_{2}^{-1}\widetilde{\beta}_{\mathrm{ols},2})^{\prime}$ (shrinking the low-curvature $\boldsymbol{h}_{2}$ coordinate faster by factor $r_{1}/r_{2} > 1$, so the path initially slides along the major ridge of the ellipse), whereas as $\lambda \to \infty$, $\lambda\widehat{\beta}_{\mathrm{ridge}}(\lambda) = \lambda(\boldsymbol{X}^{\prime}\boldsymbol{X} + \lambda\boldsymbol{I}_{2})^{-1}\boldsymbol{X}^{\prime}\boldsymbol{Y} \to \boldsymbol{X}^{\prime}\boldsymbol{Y}$ approaches $0$ tangentially to $\boldsymbol{X}^{\prime}\boldsymbol{Y}$ (coinciding with the James–Stein radial segment $\lambda \mapsto c(\lambda)\widehat{\beta}_{\mathrm{ols}}$ iff $r_{1} = r_{2}$ or $\widehat{\beta}_{\mathrm{ols}}$ is an eigenvector of $\boldsymbol{X}^{\prime}\boldsymbol{X}$).

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 170-173; manuscript p. 926.

---

### Example (Section 29.7 Illustrating Ridge Regression)

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 cross-validation ridge estimator), Definition (29.6 ridge covariance matrix estimators)

**Statement.**
*[Figure 29.2: image not reproduced; see manuscript p. 929.]*
Figure 29.2: Least Squares and Ridge Regression Estimates of the Return to Experience

To illustrate ridge regression we use the CPS dataset with the sample of Asian men with a college education (16 years of education or more) to estimate the experience profile. We consider a fifth-order polynomial in experience for the conditional mean of log wages. We start by standardizing the regressors. We first center experience at its mean, create powers up to order five, and then standardized each to have mean zero and variance one. We estimate the polynomial regression by least squares and by ridge regression, the latter shrinking the five coefficients on experience but not the intercept.

We calculate the ridge parameter by cross-validation. The cross-validation function is displayed in Figure 29.2(a) over the interval [0,60]. Since we have standardized the regressors to have zero mean and unit variance the ridge parameter is scaled comparably with sample size, which in this application is $n=875$. The cross-validation function is uniquely minimized at $\lambda=19$. I use this value of $\lambda$ for the following ridge regression estimation.

Figure 29.2(b) displays the estimated experience profiles. Least squares is displayed by dashes and ridge regression by the solid line. The ridge regression estimate is smoother and more compelling. The grey shaded region are 95\% normal confidence bands centered at the ridge regression estimate, calculated using the HC3 covariance matrix estimator (29.10).

**Referenced equations:**

$$
\widetilde{V}_{\widehat{\beta}}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}+\lambda \boldsymbol{I}_{p}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widetilde{e}_{i}(\lambda)^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}+\lambda \boldsymbol{I}_{p}\right)^{-1} \tag{29.10}
$$

**Note (addendum).** Mathematical completion: Because the five standardized polynomial experience regressors $\widetilde{\boldsymbol{X}} \in \mathbb{R}^{n \times 5}$ ($n = 875$) are centered to zero sample mean ($\mathbf{1}_{n}^{\prime}\widetilde{\boldsymbol{X}} = \mathbf{0}$) and unit sample variance ($n^{-1}\widetilde{\boldsymbol{X}}_{j}^{\prime}\widetilde{\boldsymbol{X}}_{j} = 1$, so $\operatorname{tr}(\widetilde{\boldsymbol{X}}^{\prime}\widetilde{\boldsymbol{X}}) = 5n = 4375$) while the intercept is unpenalized ($\Lambda = \operatorname{diag}(0, \lambda\boldsymbol{I}_{5})$), the augmented Gram matrix $\bigl[\begin{smallmatrix} n & \mathbf{0}^{\prime} \\ \mathbf{0} & \widetilde{\boldsymbol{X}}^{\prime}\widetilde{\boldsymbol{X}} + \lambda\boldsymbol{I}_{5} \end{smallmatrix}\bigr]$ is block-diagonal: thus $\widehat{\beta}_{0}(\lambda) = \bar{Y}$ for every $\lambda \ge 0$, $\widehat{\beta}_{\mathrm{slope}}(\lambda) = (\widetilde{\boldsymbol{X}}^{\prime}\widetilde{\boldsymbol{X}} + \lambda\boldsymbol{I}_{5})^{-1}\widetilde{\boldsymbol{X}}^{\prime}\boldsymbol{Y}$, and the leave-one-out leverage in `Theorem 29.1` equals $h_{ii}(\lambda) = n^{-1} + \widetilde{X}_{i}^{\prime}(\widetilde{\boldsymbol{X}}^{\prime}\widetilde{\boldsymbol{X}} + \lambda\boldsymbol{I}_{5})^{-1}\widetilde{X}_{i} < 1$ for all $\lambda > 0$. Note that the plotted $95\%$ normal bands using $\widetilde{V}_{\widehat{\beta}}$ (29.10) at $\lambda_{\mathrm{cv}} = 19$ ($\lambda_{\mathrm{cv}}/n \approx 0.0217$) are pointwise fixed-$\lambda$ confidence intervals for the pseudo-true ridge expectation $\mathbb{E}[\widehat{m}_{\mathrm{ridge}}(x) \mid \boldsymbol{X}]$, omitting both shrinkage bias $-\lambda(\widetilde{\boldsymbol{X}}^{\prime}\widetilde{\boldsymbol{X}} + \lambda\boldsymbol{I}_{5})^{-1}\beta_{\mathrm{slope}}$ and post-CV randomness in $\lambda_{\mathrm{cv}}$.

**Note.** Section 29.7 Illustrating Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 300-307; manuscript p. 929-930.

---

### Example (29.8 Lasso dual geometry in R2)

**Depends on:** Definition (29.8 Lasso estimator), Result (29.8 dual constrained Lasso minimization), Example (29.5 ridge dual geometry in R2)

**Statement.**
*[Figure 29.3: image not reproduced; see manuscript p. 931.]*
Figure 29.3: Lasso Dual Minimization Solution

The constraint set $\left\{\|\beta\|_{1} \leq \tau\right\}$ for the dual problem is a cross-polytope resembling a multi-faceted diamond. The minimization problem in $\mathbb{R}^{2}$ is illustrated in Figure 29.3. The sum of squared error contour sets are the ellipses with the least squares solution at the center. The constraint set is the shaded polytope. The Lasso estimator is the intersection point between the constraint set and the largest ellipse drawn. In this example it hits a vertex of the constraint set and so the constrained estimator sets $\widehat{\beta}_{1}=0$. This is a typical outcome in Lasso estimation. Since we are minimizing a quadratic subject to a polytope, solutions tend to be at vertices. This eliminates a subset of the coefficients.

The Lasso path is drawn with the dashed line. This is the sequence of solutions obtained as the constraint set is varied. The solution path has the property that it is a straight line from the least squares estimator to the $y$-axis (in this example), at which point $\beta_{2}$ is set to zero, and then the solution path follows the $y$-axis to the origin. In general, the solution path is linear on segments until a coefficient hits zero, at which point that coefficient is eliminated. In this particular example the solution path shows $\beta_{2}$ increasing while $\beta_{1}$ decreases. Thus while Lasso is a shrinkage estimator it does not shrink individual coefficients monotonically.

It is instructive to compare Figures 29.1 and 29.3 which have the same sum of squares contours. The ridge estimator is generically an interior solution with no individual coefficient set to zero, while the Lasso estimator typically sets some coefficients equal to zero. However both estimators follow similar solution paths, following the ridge of the SSE criterion rather than taking a direct path towards the origin.

**Note (printed slip).** In the discussion of the Lasso path in Figure 29.3, the text states that the path hits the $y$-axis ($\beta_{2}$-axis) "at which point $\beta_{2}$ is set to zero"; on the vertical $\beta_{2}$-axis it is $\beta_{1}$ that equals zero (matching $\widehat{\beta}_{1}=0$ in the preceding paragraph).

**Note (addendum).** Mathematical completion: Correcting the printed slip ($\widehat{\beta}_{1} = 0$ on the vertical $\beta_{2}$-axis), the dual constraint set $B_{1}(\tau) = \{\beta \in \mathbb{R}^{p} : \sum_{j=1}^{p}|\beta_{j}| \le \tau\}$ ($\tau > 0$) is the compact cross-polytope $\operatorname{conv}\{\pm\tau e_{1}, \dots, \pm\tau e_{p}\}$. On any open interval of $\lambda$ where the active set $\mathcal{A}$ and sign vector $s_{\mathcal{A}} = \operatorname{sgn}(\widehat{\beta}_{\mathcal{A}}(\lambda))$ remain constant with $\operatorname{rank}(\boldsymbol{X}_{\mathcal{A}}) = |\mathcal{A}|$, solving the active subgradient equation $-2\boldsymbol{X}_{\mathcal{A}}^{\prime}(\boldsymbol{Y} - \boldsymbol{X}_{\mathcal{A}}\widehat{\beta}_{\mathcal{A}}(\lambda)) + \lambda s_{\mathcal{A}} = 0$ gives the exact affine segment $\widehat{\beta}_{\mathcal{A}}(\lambda) = (\boldsymbol{X}_{\mathcal{A}}^{\prime}\boldsymbol{X}_{\mathcal{A}})^{-1}(\boldsymbol{X}_{\mathcal{A}}^{\prime}\boldsymbol{Y} - \frac{\lambda}{2}s_{\mathcal{A}})$. Notably, in $\mathbb{R}^{2}$ with $\boldsymbol{X}^{\prime}\boldsymbol{X} = \bigl[\begin{smallmatrix} d_{1} & c \\ c & d_{2} \end{smallmatrix}\bigr] > 0$ and $\widehat{\beta}_{\mathrm{ols}} > 0$ ($s = (1, 1)^{\prime}$), $\frac{d}{d\lambda}\widehat{\beta}(\lambda) = -\frac{1}{2(d_{1}d_{2} - c^{2})}\binom{d_{2} - c}{d_{1} - c}$: thus $\widehat{\beta}_{2}(\lambda)$ strictly *increases* as $\lambda$ increases (shrinking $\tau$) precisely when $d_{1} < c < d_{2}$ (unequal column norms, e.g. $d_{1} = 1, d_{2} = 9, c = 2$, where $\frac{d}{d\lambda}\widehat{\beta} = (-0.7, +0.1)^{\prime}$ until $\widehat{\beta}_{1}$ hits $0$; if columns in $\mathbb{R}^{2}$ are unit-standardized $d_{1} = d_{2} = 1$ with $|c| < 1$, both $1 \mp c > 0$ so $|\widehat{\beta}_{j}(\lambda)|$ is monotone in $\mathbb{R}^{2}$, whereas non-monotonicity occurs even for unit-standardized columns once $p \ge 3$).

**Note.** Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 345-352; manuscript p. 931.

---

### Example (29.8 comparing selection ridge and Lasso under orthogonality)

**Depends on:** Definition (29.5 ridge regression estimator), Result (29.8 Lasso under orthogonal regressors)

**Statement.**
*[Figure 29.4: image not reproduced; see manuscript p. 932.]*
Figure 29.4: Transformations of Least Squares Estimates by Selection, Ridge, and Lasso

It is constructive to contrast this behavior with ridge regression and selection estimation. When $\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{k}$ the ridge estimator equals $\widehat{\beta}_{\text {ridge }}=(1+\lambda)^{-1} \widehat{\beta}_{\text {ols }}$ so shrinks the coefficients towards zero by a common multiple. A selection estimator (for simplicity consider selection based on a homoskedastic t-test with $\widehat{\sigma}^{2}=1$ and critical value $c$ ) equals $\widehat{\beta}_{\text {select }}=\mathbb{1}\left\{\left|\widehat{\beta}_{\text {ols }, j}\right|>c\right\} \widehat{\beta}_{\text {ols }, j}$. Thus the Lasso, ridge, and selection estimates are all transformations of the least squares coefficient estimate. We illustrate these transformations in Figure 29.4. Panel (a) displays the selection and ridge transformations, and panel (b) displays the Lasso transformation.

The Lasso and ridge estimators are continuous functions while the selection estimator is a discontinuous function. The Lasso and selection estimators are thresholding functions, meaning that the function equals zero for a region about the origin. Thresholding estimators are selection estimators because they equal zero when the least squares estimator is sufficiently small. The Lasso function is a "soft thresholding" rule as it is a continuous function with bounded first derivative. The selection estimator is a "hard thresholding" rule as it is discontinuous. Hard thresholding rules tend to have high variance due to the discontinuous transformation. Consequently, we expect the Lasso to have reduced variance relative to selection estimators, permitting overall lower MSE.

**Note (printed slip).** The orthogonal-regressor comparison prints $\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{k}$ for $p$-dimensional $X$ (read $\boldsymbol{I}_{p}$) and prints $\widehat{\beta}_{\text{select}}=\mathbb{1}\left\{\left|\widehat{\beta}_{\text{ols}, j}\right|>c\right\} \widehat{\beta}_{\text{ols}, j}$ without the coordinate subscript $j$ on the left-hand side (read $\widehat{\beta}_{\text{select}, j}$).

**Note (addendum).** Mathematical completion: Correcting $\boldsymbol{I}_{k}$ to $\boldsymbol{I}_{p}$ and $\widehat{\beta}_{\mathrm{select}}$ to $\widehat{\beta}_{\mathrm{select},j}$, under $\boldsymbol{X}^{\prime}\boldsymbol{X} = \boldsymbol{I}_{p}$ ($n \ge p$) and $e \mid \boldsymbol{X} \sim \mathrm{N}(0, \boldsymbol{I}_{n})$ so $\widehat{\beta}_{\mathrm{ols},j} \sim \mathrm{N}(\beta_{j}, 1)$, the Lasso soft-thresholding map $\eta_{\mathrm{S}}(t; \lambda/2) = \operatorname{sgn}(t)\max(|t| - \lambda/2, 0)$ is globally $1$-Lipschitz and weakly differentiable (`hansen_2022_probabilitystatistics :: Theorem 15.4`, Stein's Lemma, giving exact coordinate MSE $1 + \mathbb{E}[\min(\widehat{\beta}_{\mathrm{ols},j}^{2}, (\lambda/2)^{2}) - 2\mathbb{1}\{|\widehat{\beta}_{\mathrm{ols},j}| \le \lambda/2\}]$; Donoho and Johnstone (1994)), whereas hard thresholding $\eta_{\mathrm{H}}(t; c) = t\mathbb{1}\{|t| > c\}$ has jump discontinuities of size $c$ at $t = \pm c$ that inflate variance when $|\beta_{j}| \approx c$. Note, however, that Lasso does *not* dominate hard selection uniformly over all $\beta_{j} \in \mathbb{R}$: as $|\beta_{j}| \to \infty$, hard-thresholding coordinate MSE converges exponentially to $1$ (oracle OLS risk), whereas soft thresholding retains a constant shrinkage bias $\mp\lambda/2$ so its coordinate MSE converges to $1 + \lambda^{2}/4 > 1$ (Fan and Li (2001)).

**Note.** Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 373-378; manuscript p. 932-933.

**Note (references).** (1) Donoho, David L. and Iain M. Johnstone (1994): “Ideal spatial adaptation by wavelet shrinkage,” *Biometrika*, 81, 425-455. · [DOI 10.1093/biomet/81.3.425](https://doi.org/10.1093/biomet/81.3.425) (2) Fan, Jianqing and Runze Li (2001): “Variable selection via nonconcave penalized likelihood and its oracle properties,” *Journal of the American Statistical Association*, 96, 1348-1360. · [DOI 10.1198/016214501753382273](https://doi.org/10.1198/016214501753382273) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (29.12 dense equal-coefficients failure of approximate sparsity)

**Depends on:** Definition (29.12 best sparse approximation and error), Assumption 29.2

**Statement.**
The approximate sparsity condition fails when the regressors cannot be easily ordered. Suppose, for example, that $\boldsymbol{Q}_{n}=\boldsymbol{I}_{p}$ and all elements of $\beta$ have common value $\delta$. In this case $r_{K}=\delta$ which does not decrease with $K$. In this context Assumption 29.2 does not hold and the convergence results of Belloni, Chen, Chernozhukov, and Hansen (2012) do not apply.

**Note (addendum).** Mathematical completion: Three precision adjustments make the example exact: (1) since $r_{K} = \|\boldsymbol{Q}_{n}(\beta - \beta_{K})\|_{\infty} \ge 0$ is a norm while $\delta \in \mathbb{R}$ may be negative, read $r_{K} = |\delta|$ (assuming $\delta \ne 0$); (2) under $\boldsymbol{Q}_{n} = \boldsymbol{I}_{p}$ (which as a sample Gram matrix $n^{-1}\boldsymbol{X}^{\prime}\boldsymbol{X}$ requires $p \le n$) and $\beta = \delta\mathbf{1}_{p}$, for every $1 \le K \le p - 1$ any $b \in \mathbb{R}^{p}$ with $\|b\|_{0} \le K$ has at least $p - K \ge 1$ zero entries $j_{0} \notin \operatorname{supp}(b)$, forcing $\|\boldsymbol{I}_{p}(\beta - b)\|_{\infty} \ge |\delta - 0| = |\delta|$ (attained by setting $b_{j} = \delta$ on any $K$ indices), so $r_{K} = |\delta|$ for all $1 \le K \le p - 1$ (whereas at $K = p$, $b = \beta \in B_{p}$ gives $r_{p} = 0$); and (3) in the asymptotic regime $p = p_{n} \to \infty$ with fixed $\delta \ne 0$, $r_{K} = |\delta|$ fails to decay as $K \to \infty$, violating `Assumption 29.2` (and even under unit-$\ell_{2}$ scaling $\delta_{n} = p_{n}^{-1/2}$, the $L^{2}(\mathbb{P}_{n})$ sparse approximation error $\min_{\|b\|_{0} \le K}\|\beta - b\|_{2} = \sqrt{1 - K/p_{n}}$ fails to vanish for any $K = o(p_{n})$).

**Note.** Section 29.12 Approximate Sparsity. Source passage: Ch_29/Ch_29.md, lines 523-523; manuscript p. 937.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626)

---

### Example (29.16 Buhlmann and Yu bagged selection estimator)

**Depends on:** Definition (29.16 bagging estimator), Theorem 28.17

**Statement.**
To understand the bagging process we use an example from Bühlmann and Yu (2002). As in Section 28.16 suppose that $\widehat{\theta} \sim \mathrm{N}(\theta, 1)$ and consider a selection estimator based on a 5\% test, $\widehat{\theta}_{\text {pms }}=\widehat{\theta} \mathbb{1}\left\{\widehat{\theta}^{2} \geq c\right\}=h(\widehat{\theta})$ where $c=3.84$ and $h(t)=t \mathbb{1}\left\{t^{2} \geq c\right\}$. Applying Theorem 28.17, equation (28.38), we can calculate that $\mathbb{E}\left[\widehat{\theta}_{\mathrm{pms}}\right]=g(\theta)$ where $g(t)=t\left(1-F_{3}\left(c, t^{2}\right)\right)$ and $F_{r}(x, \lambda)$ is the non-central chi-square distribution function ${ }^{3}$. This representation is not intuitive so it is better to visualize its graph. The functions $h(t)$ and $g(t)$ are plotted in Figure 29.5(a). The selection function $h(t)$ is identical to the plot in Figure 29.4(a). The function $g(t)$ is a smoothed version of $h(t)$, everywhere continuous and differentiable.

Suppose that the bagging estimator is constructed using the parametric bootstrap $\widehat{\theta}^{*} \sim \mathrm{~N}(\widehat{\theta}, 1)$. The bootstrap selection estimator is $\widehat{\theta}_{\text {pms }}^{*}=h\left(\widehat{\theta}^{*}\right)$. It follows that the bagging estimator is $\widehat{\theta}_{\text {bag }}=\mathbb{E}^{*}\left[\widehat{\theta}_{\text {pms }}^{*}\right]=$ $\mathbb{E}^{*}\left[h\left(\widehat{\theta}^{*}\right)\right]=g(\widehat{\theta})$. Thus while the selection estimator $\widehat{\theta}_{\mathrm{pms}}=h(\widehat{\theta})$ is the hard threshold transformation $h(t)$ applied to $\widehat{\theta}$, the bagging estimator $\widehat{\theta}_{\text {bag }}=g(\widehat{\theta})$ is the smoothed transformation $g(t)$ applied to $\widehat{\theta}$. Thus Figure 29.5(a) displays how $\widehat{\theta}_{\text {pms }}$ and $\widehat{\theta}_{\text {bag }}$ are transformations of $\widehat{\theta}$, with the bagging estimator a smooth transformation rather than a hard threshold transformation.

*[Figure 29.5: image not reproduced; see manuscript p. 941.]*
Figure 29.5: Bagging and Selection

Bühlmann and Yu (2002) argue that smooth transformations generally have lower variances than hard threshold transformations, and thus argue that $\widehat{\theta}_{\text {bag }}$ will generally have lower variance than $\widehat{\theta}_{\text {pms }}$. This is difficult to demonstrate as a general principle but seems satisfied in specific examples. For our example we display ${ }^{4}$ in Figure 29.5(b) the MSE of the selection estimator $\widehat{\theta}_{\text {pms }}$ and its bagged verion $\widehat{\theta}_{\text {bag }}$ as functions of $\theta$. As we learned in Section 28.16, the MSE of the selection estimator $\widehat{\theta}_{\mathrm{pms}}$ is a humpshaped function of $\theta$. In Figure 29.5(b) we can see that the MSE of the bagged estimator is considerably reduced relative to the selection estimator for most values of $\theta$. The reduction in MSE is greatest in the region where the MSE of $\widehat{\theta}_{\mathrm{pms}}$ is greatest. Bühlmann and Yu (2002) also calculate that most of this MSE reduction is due to a reduction in the variance of the bagged estimator.

**Referenced equations:**

$$
\begin{aligned}
\mathbb{E}\left[X h\left(X^{\prime} X\right)\right] & =\theta \mathbb{E}\left[h\left(Q_{K+2}\right)\right]  \tag{28.38}
\end{aligned}
$$

**Note (addendum).** Mathematical completion: In applying `Theorem 28.17` eq. (28.38) ($\mathbb{E}[X\tilde{h}(X^{\prime}X)] = \theta\mathbb{E}[\tilde{h}(Q_{K+2})]$) to $\widehat{\theta} \sim \mathrm{N}(\theta, 1)$, set $K = 1$ and $\tilde{h}(u) := \mathbb{1}\{u \ge c\}$ (distinguishing $\tilde{h}(u)$ on $[0, \infty)$ from $h(t) = t\mathbb{1}\{t^{2} \ge c\} = t\tilde{h}(t^{2})$ on $\mathbb{R}$); since $Q_{3} \sim \chi_{3}^{2}(\theta^{2})$ is absolutely continuous ($\mathbb{P}[Q_{3} = c] = 0$), $\mathbb{E}[\widehat{\theta}_{\mathrm{pms}}] = \theta\mathbb{E}[\mathbb{1}\{Q_{3} \ge c\}] = \theta(1 - F_{3}(c, \theta^{2})) = g(\theta)$. Equivalently, direct Gaussian integration of $Z \sim \mathrm{N}(t, 1)$ ($c > 0$) using $(z - t)\phi(z - t) = -\phi^{\prime}(z - t)$ yields the explicit $C^{\infty}$ closed form cited in Footnote 3 (Bühlmann and Yu (2002, Proposition 2.2)): $g(t) = \int_{|z| \ge \sqrt{c}} z\phi(z - t)\,dz = t\bigl[\Phi(t - \sqrt{c}) + \Phi(-t - \sqrt{c})\bigr] + \phi(t - \sqrt{c}) - \phi(t + \sqrt{c})$, whose derivative $g^{\prime}(t) = \Phi(t - \sqrt{c}) + \Phi(-t - \sqrt{c}) + \sqrt{c}\bigl[\phi(t - \sqrt{c}) + \phi(t + \sqrt{c})\bigr] > 0$ is smooth and bounded on $\mathbb{R}$ and satisfies $|g(t) - t| \to 0$ super-exponentially as $|t| \to \infty$. Conditioning on $\widehat{\theta}$ under $\widehat{\theta}^{*} \mid \widehat{\theta} \sim \mathrm{N}(\widehat{\theta}, 1)$ immediately gives $\widehat{\theta}_{\mathrm{bag}} = \mathbb{E}^{*}[h(\widehat{\theta}^{*})] = g(\widehat{\theta})$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 628-635; manuscript p. 940-941.

**Note (references).** (1) Bühlmann, Peter and Bin Yu (2002): “Analyzing bagging,” *The Annals of Statistics*, 30, 927-961 . · [DOI 10.1214/aos/1031689014](https://doi.org/10.1214/aos/1031689014)
