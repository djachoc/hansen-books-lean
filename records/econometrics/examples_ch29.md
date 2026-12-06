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

To visualize the constraint problem see Figure 29.1 which plots an example in $ℝ^{2}$. The constraint set $\beta^{\prime} \beta \leq \tau$ is displayed as the ball about the origin and the contour sets of the sum of squared errors are displayed as ellipses. The least squares estimator is the center of the ellipses, while the ridge regression estimator is the point on the circle where the contour is tangent. This shrinks the least squares coefficient towards the zero vector. Unlike the Stein estimator, however, it does not shrink along the line segment connecting least squares with the origin, rather it shrinks along a trajectory determined by the degree of correlation between the variables. This trajectory is displayed with the dashed lines, marked as "Ridge path". This is the sequence of ridge regression coefficients obtained as $\lambda$ is varied from 0 to $\infty$. When $\lambda=0$ the ridge estimator equals least squares. For small $\lambda$ the ridge estimator moves slightly towards the origin by sliding along the ridge of the contour set. As $\lambda$ increases the ridge estimator takes a more direct path towards the origin. This is unlike the Stein estimator which shrinks the least squares estimator towards the origin along the connecting line segment.

**Note (addendum).** Mathematical completion: Assuming $𝑿^{\prime}𝑿 \gt 0$ in $ℝ^{2}$ with distinct eigenvalues $𝑿^{\prime}𝑿 = 𝑯^{\prime}\mathop{\mathrm{diag}}\nolimits(r _ {1}, r _ {2})𝑯$ ($r _ {1} \gt r _ {2} \gt 0$) and $0 \lt \tau \lt \Vert\widehat{\beta} _ {\mathrm{ols}}\Vert _ {2}^{2}$, the SSE level sets $\lbrace\beta \in ℝ^{2} : (\beta - \widehat{\beta} _ {\mathrm{ols}})^{\prime}𝑿^{\prime}𝑿(\beta - \widehat{\beta} _ {\mathrm{ols}}) = c\rbrace$ are nondegenerate ellipses whose major ("ridge") axis aligns with the smaller-eigenvalue eigenvector $𝒉 _ {2}$. In principal-axis coordinates $\widetilde{\beta}(\lambda) := 𝑯\widehat{\beta} _ {\mathrm{ridge}}(\lambda) = \bigl(\frac{r _ {1}}{r _ {1} + \lambda}\widetilde{\beta} _ {\mathrm{ols},1},\thinspace \frac{r _ {2}}{r _ {2} + \lambda}\widetilde{\beta} _ {\mathrm{ols},2}\bigr)^{\prime}$, differentiating at $\lambda = 0^{+}$ gives $\widetilde{\beta}^{\prime}(0^{+}) = -(r _ {1}^{-1}\widetilde{\beta} _ {\mathrm{ols},1},\thinspace r _ {2}^{-1}\widetilde{\beta} _ {\mathrm{ols},2})^{\prime}$ (shrinking the low-curvature $𝒉 _ {2}$ coordinate faster by factor $r _ {1}/r _ {2} \gt 1$, so the path initially slides along the major ridge of the ellipse), whereas as $\lambda \to \infty$, $\lambda\widehat{\beta} _ {\mathrm{ridge}}(\lambda) = \lambda(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {2})^{-1}𝑿^{\prime}𝒀 \to 𝑿^{\prime}𝒀$ approaches ${0}$ tangentially to $𝑿^{\prime}𝒀$ (coinciding with the James–Stein radial segment $\lambda \mapsto c(\lambda)\widehat{\beta} _ {\mathrm{ols}}$ iff $r _ {1} = r _ {2}$ or $\widehat{\beta} _ {\mathrm{ols}}$ is an eigenvector of $𝑿^{\prime}𝑿$).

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
    \widetilde{V} _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widetilde{e} _ {i}(\lambda)^{2}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.10)
$$

**Note (addendum).** Mathematical completion: Because the five standardized polynomial experience regressors $\widetilde{𝑿} \in ℝ^{n \times 5}$ ($n = 875$) are centered to zero sample mean ($𝟏 _ {n}^{\prime}\widetilde{𝑿} = 𝟎$) and unit sample variance ($n^{-1}\widetilde{𝑿} _ {j}^{\prime}\widetilde{𝑿} _ {j} = 1$, so $\mathop{\mathrm{tr}}\nolimits(\widetilde{𝑿}^{\prime}\widetilde{𝑿}) = 5n = 4375$) while the intercept is unpenalized ($\Lambda = \mathop{\mathrm{diag}}\nolimits(0, \lambda 𝑰 _ {5}){}$), the augmented Gram matrix $\bigl[\substack{n\cr 𝟎}\mkern4mu \substack{𝟎^{\prime}\cr \widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5}}\bigr]$ is block-diagonal: thus $\widehat{\beta} _ {0}(\lambda) = \bar{Y}$ for every ${\lambda \ge 0}$, $\widehat{\beta} _ {\mathrm{slope}}(\lambda) = (\widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5})^{-1}\widetilde{𝑿}^{\prime}𝒀$, and the leave-one-out leverage in `Theorem 29.1` equals $h _ {ii}(\lambda) = n^{-1} + \widetilde{X} _ {i}^{\prime}(\widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5})^{-1}\widetilde{X} _ {i} \lt 1$ for all ${\lambda \gt 0}$. Note that the plotted $95{\char"25}$ normal bands using $\widetilde{V} _ {\widehat{\beta}}$ (29.10) at $\lambda _ {\mathrm{cv}} = 19$ ($\lambda _ {\mathrm{cv}}/n \approx 0.0217$) are pointwise $\text{fixed-}\lambda$ confidence intervals for the pseudo-true ridge expectation $𝔼[\widehat{m} _ {\mathrm{ridge}}(x) \mid 𝑿]$, omitting both shrinkage bias $-\lambda(\widetilde{𝑿}^{\prime}\widetilde{𝑿} + \lambda 𝑰 _ {5})^{-1}\beta _ {\mathrm{slope}}$ and post-CV randomness in $\lambda _ {\mathrm{cv}}$.

**Note.** Section 29.7 Illustrating Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 300-307; manuscript p. 929-930.

---

### Example (29.8 Lasso dual geometry in R2)

**Depends on:** Definition (29.8 Lasso estimator), Result (29.8 dual constrained Lasso minimization), Example (29.5 ridge dual geometry in R2)

**Statement.**
*[Figure 29.3: image not reproduced; see manuscript p. 931.]*
Figure 29.3: Lasso Dual Minimization Solution

The constraint set $\left\lbrace\Vert\beta\Vert _ {1} \leq \tau\right\rbrace$ for the dual problem is a cross-polytope resembling a multi-faceted diamond. The minimization problem in $ℝ^{2}$ is illustrated in Figure 29.3. The sum of squared error contour sets are the ellipses with the least squares solution at the center. The constraint set is the shaded polytope. The Lasso estimator is the intersection point between the constraint set and the largest ellipse drawn. In this example it hits a vertex of the constraint set and so the constrained estimator sets $\widehat{\beta} _ {1}=0$. This is a typical outcome in Lasso estimation. Since we are minimizing a quadratic subject to a polytope, solutions tend to be at vertices. This eliminates a subset of the coefficients.

The Lasso path is drawn with the dashed line. This is the sequence of solutions obtained as the constraint set is varied. The solution path has the property that it is a straight line from the least squares estimator to the $y$-axis (in this example), at which point $\beta _ {2}$ is set to zero, and then the solution path follows the $y$-axis to the origin. In general, the solution path is linear on segments until a coefficient hits zero, at which point that coefficient is eliminated. In this particular example the solution path shows $\beta _ {2}$ increasing while $\beta _ {1}$ decreases. Thus while Lasso is a shrinkage estimator it does not shrink individual coefficients monotonically.

It is instructive to compare Figures 29.1 and 29.3 which have the same sum of squares contours. The ridge estimator is generically an interior solution with no individual coefficient set to zero, while the Lasso estimator typically sets some coefficients equal to zero. However both estimators follow similar solution paths, following the ridge of the SSE criterion rather than taking a direct path towards the origin.

**Note (printed slip).** In the discussion of the Lasso path in Figure 29.3, the text states that the path hits the $y$-axis ($\beta _ {2}$-axis) "at which point $\beta _ {2}$ is set to zero"; on the vertical $\beta _ {2}$-axis it is $\beta _ {1}$ that equals zero (matching $\widehat{\beta} _ {1}=0$ in the preceding paragraph).

**Note (addendum).** Mathematical completion: Correcting the printed slip ($\widehat{\beta} _ {1} = 0$ on the vertical $\beta _ {2}$-axis), the dual constraint set $B _ {1}(\tau) = \lbrace\beta \in ℝ^{p} : \sum _ {j=1}^{p}\vert\beta _ {j}\vert \le \tau\rbrace$ (${\tau \gt 0}$) is the compact cross-polytope $\mathop{\mathrm{conv}}\nolimits\lbrace\pm\tau e _ {1}, \dots, \pm\tau e _ {p}\rbrace$. On any open interval of $\lambda$ where the active set $𝒜$ and sign vector $s _ {𝒜} = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {𝒜}(\lambda))$ remain constant with $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {𝒜}) = \vert 𝒜\vert$, solving the active subgradient equation $-2𝑿 _ {𝒜}^{\prime}(𝒀 - 𝑿 _ {𝒜}\widehat{\beta} _ {𝒜}(\lambda)) + \lambda s _ {𝒜} = 0$ gives the exact affine segment $\widehat{\beta} _ {𝒜}(\lambda) = (𝑿 _ {𝒜}^{\prime}𝑿 _ {𝒜})^{-1}(𝑿 _ {𝒜}^{\prime}𝒀 - \frac{\lambda}{2}s _ {𝒜})$. Notably, in $ℝ^{2}$ with $𝑿^{\prime}𝑿 = \bigl[\substack{d _ {1}\cr c}\mkern4mu \substack{c\cr d _ {2}}\bigr] \gt 0$ and $\widehat{\beta} _ {\mathrm{ols}} \gt 0$ ($s = (1, 1)^{\prime}$), $\frac{d}{d\lambda}\widehat{\beta}(\lambda) = -\frac{1}{2(d _ {1}d _ {2} - c^{2})}\binom{d _ {2} - c}{d _ {1} - c}$: thus $\widehat{\beta} _ {2}(\lambda)$ strictly *increases* as $\lambda$ increases (shrinking $\tau$) precisely when $d _ {1} \lt c \lt d _ {2}$ (unequal column norms, e.g. $d _ {1} = 1, d _ {2} = 9, c = 2$, where $\frac{d}{d\lambda}\widehat{\beta} = (-0.7, +0.1)^{\prime}$ until $\widehat{\beta} _ {1}$ hits ${0}$; if columns in $ℝ^{2}$ are unit-standardized $d _ {1} = d _ {2} = 1$ with $\vert c\vert \lt 1$, both $1 \mp c \gt 0$ so $\vert\widehat{\beta} _ {j}(\lambda)\vert$ is monotone in $ℝ^{2}$, whereas non-monotonicity occurs even for unit-standardized columns once $p \ge 3$).

**Note.** Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 345-352; manuscript p. 931.

---

### Example (29.8 comparing selection ridge and Lasso under orthogonality)

**Depends on:** Definition (29.5 ridge regression estimator), Result (29.8 Lasso under orthogonal regressors)

**Statement.**
*[Figure 29.4: image not reproduced; see manuscript p. 932.]*
Figure 29.4: Transformations of Least Squares Estimates by Selection, Ridge, and Lasso

It is constructive to contrast this behavior with ridge regression and selection estimation. When $𝑿^{\prime} 𝑿=𝑰 _ {k}$ the ridge estimator equals $\widehat{\beta} _ {\text {ridge }}=(1+\lambda)^{-1} \widehat{\beta} _ {\text {ols }}$ so shrinks the coefficients towards zero by a common multiple. A selection estimator (for simplicity consider selection based on a homoskedastic t-test with $\widehat{\sigma}^{2}=1$ and critical value $c$ ) equals $\widehat{\beta} _ {\text {sel{}ect }}=\mathbb{1}\left\lbrace\left\vert\widehat{\beta} _ {\text {ols }, j}\right\vert\gt c\right\rbrace \widehat{\beta} _ {\text {ols }, j}$. Thus the Lasso, ridge, and selection estimates are all transformations of the least squares coefficient estimate. We illustrate these transformations in Figure 29.4. Panel (a) displays the selection and ridge transformations, and panel (b) displays the Lasso transformation.

The Lasso and ridge estimators are continuous functions while the selection estimator is a discontinuous function. The Lasso and selection estimators are thresholding functions, meaning that the function equals zero for a region about the origin. Thresholding estimators are selection estimators because they equal zero when the least squares estimator is sufficiently small. The Lasso function is a "soft thresholding" rule as it is a continuous function with bounded first derivative. The selection estimator is a "hard thresholding" rule as it is discontinuous. Hard thresholding rules tend to have high variance due to the discontinuous transformation. Consequently, we expect the Lasso to have reduced variance relative to selection estimators, permitting overall lower MSE.

**Note (printed slip).** The orthogonal-regressor comparison prints $𝑿^{\prime} 𝑿=𝑰 _ {k}$ for $p$-dimensional $X$ (read $𝑰 _ {p}$) and prints $\widehat{\beta} _ {\text{sel{}ect}}=\mathbb{1}\left\lbrace\left\vert\widehat{\beta} _ {\text{ols}, j}\right\vert\gt c\right\rbrace \widehat{\beta} _ {\text{ols}, j}$ without the coordinate subscript $j$ on the left-hand side (read $\widehat{\beta} _ {\text{sel{}ect}, j}$).

**Note (addendum).** Mathematical completion: Correcting $𝑰 _ {k}$ to $𝑰 _ {p}$ and $\widehat{\beta} _ {\mathrm{sel{}ect}}$ to $\widehat{\beta} _ {\mathrm{sel{}ect},j}$, under $𝑿^{\prime}𝑿 = 𝑰 _ {p}$ ($n \ge p$) and $e \mid 𝑿 \sim \mathrm{N}(0, 𝑰 _ {n})$ so $\widehat{\beta} _ {\mathrm{ols},j} \sim \mathrm{N}(\beta _ {j}, 1)$, the Lasso soft-thresholding map $\eta _ {\mathrm{S}}(t; \lambda/2) = \mathop{\mathrm{sgn}}\nolimits(t)\max(\vert t\vert - \lambda/2, 0)$ is globally ${1}$-Lipschitz and weakly differentiable (`hansen_2022_probabilitystatistics :: Theorem 15.4`, Stein's Lemma, giving exact coordinate MSE $1 + 𝔼[\min(\widehat{\beta} _ {\mathrm{ols},j}^{2}, (\lambda/2)^{2}) - 2\mathbb{1}\lbrace\vert\widehat{\beta} _ {\mathrm{ols},j}\vert \le \lambda/2\rbrace]$; Donoho and Johnstone (1994)), whereas hard thresholding $\eta _ {\mathrm{H}}(t; c) = t\mathbb{1}\lbrace\vert t\vert \gt c\rbrace$ has jump discontinuities of size $c$ at $t = \pm c$ that inflate variance when $\vert\beta _ {j}\vert \approx c$. Note, however, that Lasso does *not* dominate hard selection uniformly over all $\beta _ {j} \in ℝ$: as $\vert\beta _ {j}\vert \to \infty$, hard-thresholding coordinate MSE converges exponentially to ${1}$ (oracle OLS risk), whereas soft thresholding retains a constant shrinkage bias $\mp\lambda/2$ so its coordinate MSE converges to $1 + \lambda^{2}/4 \gt 1$ (Fan and Li (2001)).

**Note.** Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 373-378; manuscript p. 932-933.

**Note (references).** (1) Donoho, David L. and Iain M. Johnstone (1994): “Ideal spatial adaptation by wavelet shrinkage,” *Biometrika*, 81, 425-455. · [DOI 10.1093/biomet/81.3.425](https://doi.org/10.1093/biomet/81.3.425) (2) Fan, Jianqing and Runze Li (2001): “Variable selection via nonconcave penalized likelihood and its oracle properties,” *Journal of the American Statistical Association*, 96, 1348-1360. · [DOI 10.1198/016214501753382273](https://doi.org/10.1198/016214501753382273) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (29.12 dense equal-coefficients failure of approximate sparsity)

**Depends on:** Definition (29.12 best sparse approximation and error), Assumption 29.2

**Statement.**
The approximate sparsity condition fails when the regressors cannot be easily ordered. Suppose, for example, that $𝑸 _ {n}=𝑰 _ {p}$ and all elements of $\beta$ have common value $\delta$. In this case $r _ {K}=\delta$ which does not decrease with $K$. In this context Assumption 29.2 does not hold and the convergence results of Belloni, Chen, Chernozhukov, and Hansen (2012) do not apply.

**Note (addendum).** Mathematical completion: Three precision adjustments make the example exact: (1) since $r _ {K} = \Vert 𝑸 _ {n}(\beta - \beta _ {K})\Vert _ {\infty} \ge 0$ is a norm while $\delta \in ℝ$ may be negative, read $r _ {K} = \vert\delta\vert$ (assuming ${\delta \ne 0}$); (2) under $𝑸 _ {n} = 𝑰 _ {p}$ (which as a sample Gram matrix $n^{-1}𝑿^{\prime}𝑿$ requires $p \le n$) and $\beta = \delta 𝟏 _ {p}$, for every $1 \le K \le p - 1$ any $b \in ℝ^{p}$ with $\Vert b\Vert _ {0} \le K$ has at least $p - K \ge 1$ zero entries $j _ {0} \notin \mathop{\mathrm{supp}}\nolimits(b)$, forcing $\Vert 𝑰 _ {p}(\beta - b)\Vert _ {\infty} \ge \vert\delta - 0\vert = \vert\delta\vert$ (attained by setting $b _ {j} = \delta$ on any $K$ indices), so $r _ {K} = \vert\delta\vert$ for all $1 \le K \le p - 1$ (whereas at $K = p$, $b = \beta \in B _ {p}$ gives $r _ {p} = 0$); and (3) in the asymptotic regime $p = p _ {n} \to \infty$ with fixed ${\delta \ne 0}$, $r _ {K} = \vert\delta\vert$ fails to decay as $K \to \infty$, violating `Assumption 29.2` (and even under $\text{unit-}\ell _ {2}$ scaling $\delta _ {n} = p _ {n}^{-1/2}$, the $L^{2}(ℙ _ {n})$ sparse approximation error $\min _ {\Vert b\Vert _ {0} \le K}\Vert\beta - b\Vert _ {2} = \sqrt{1 - K/p _ {n}}$ fails to vanish for any $K = o(p _ {n}){}$).

**Note.** Section 29.12 Approximate Sparsity. Source passage: Ch_29/Ch_29.md, lines 523-523; manuscript p. 937.

**Note (references).** (1) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626)

---

### Example (29.16 Buhlmann and Yu bagged selection estimator)

**Depends on:** Definition (29.16 bagging estimator), Theorem 28.17

**Statement.**
To understand the bagging process we use an example from Bühlmann and Yu (2002). As in Section 28.16 suppose that $\widehat{\theta} \sim \mathrm{N}(\theta, 1)$ and consider a selection estimator based on a 5\% test, $\widehat{\theta} _ {\text {pms }}=\widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{2} \geq c\right\rbrace=h(\widehat{\theta})$ where $c=3.84$ and $h(t)=t \mathbb{1}\left\lbrace t^{2} \geq c\right\rbrace$. Applying Theorem 28.17, equation (28.38), we can calculate that $𝔼\left[\widehat{\theta} _ {\mathrm{pms}}\right]=g(\theta)$ where $g(t)=t\left(1-F _ {3}\left(c, t^{2}\right)\right)$ and $F _ {r}(x, \lambda)$ is the non-central chi-square distribution function ${ }^{3}$. This representation is not intuitive so it is better to visualize its graph. The functions $h(t)$ and $g(t)$ are plotted in Figure 29.5(a). The selection function $h(t)$ is identical to the plot in Figure 29.4(a). The function $g(t)$ is a smoothed version of $h(t)$, everywhere continuous and differentiable.

Suppose that the bagging estimator is constructed using the parametric bootstrap $\widehat{\theta}^{\ast} \sim \mathrm{\nobreakspace N}(\widehat{\theta}, 1)$. The bootstrap selection estimator is $\widehat{\theta} _ {\text {pms }}^{\ast}=h\left(\widehat{\theta}^{\ast}\right)$. It follows that the bagging estimator is $\widehat{\theta} _ {\text {bag }}=𝔼^{\ast}\left[\widehat{\theta} _ {\text {pms }}^{\ast}\right]=$ $𝔼^{\ast}\left[h\left(\widehat{\theta}^{\ast}\right)\right]=g(\widehat{\theta})$. Thus while the selection estimator $\widehat{\theta} _ {\mathrm{pms}}=h(\widehat{\theta})$ is the hard threshold transformation $h(t)$ applied to $\widehat{\theta}$, the bagging estimator $\widehat{\theta} _ {\text {bag }}=g(\widehat{\theta})$ is the smoothed transformation $g(t)$ applied to $\widehat{\theta}$. Thus Figure 29.5(a) displays how $\widehat{\theta} _ {\text {pms }}$ and $\widehat{\theta} _ {\text {bag }}$ are transformations of $\widehat{\theta}$, with the bagging estimator a smooth transformation rather than a hard threshold transformation.

*[Figure 29.5: image not reproduced; see manuscript p. 941.]*
Figure 29.5: Bagging and Selection

Bühlmann and Yu (2002) argue that smooth transformations generally have lower variances than hard threshold transformations, and thus argue that $\widehat{\theta} _ {\text {bag }}$ will generally have lower variance than $\widehat{\theta} _ {\text {pms }}$. This is difficult to demonstrate as a general principle but seems satisfied in specific examples. For our example we display ${ }^{4}$ in Figure 29.5(b) the MSE of the selection estimator $\widehat{\theta} _ {\text {pms }}$ and its bagged verion $\widehat{\theta} _ {\text {bag }}$ as functions of $\theta$. As we learned in Section 28.16, the MSE of the selection estimator $\widehat{\theta} _ {\mathrm{pms}}$ is a humpshaped function of $\theta$. In Figure 29.5(b) we can see that the MSE of the bagged estimator is considerably reduced relative to the selection estimator for most values of $\theta$. The reduction in MSE is greatest in the region where the MSE of $\widehat{\theta} _ {\mathrm{pms}}$ is greatest. Bühlmann and Yu (2002) also calculate that most of this MSE reduction is due to a reduction in the variance of the bagged estimator.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[X h\left(X^{\prime} X\right)\right] & =\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]  \qquad (28.38)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In applying `Theorem 28.17` eq. (28.38) ($𝔼[X\tilde{h}(X^{\prime}X)] = \theta 𝔼[\tilde{h}(Q _ {K+2})]$) to $\widehat{\theta} \sim \mathrm{N}(\theta, 1)$, set $K = 1$ and $\tilde{h}(u) := \mathbb{1}\lbrace u \ge c\rbrace$ (distinguishing $\tilde{h}(u)$ on $[0, \infty)$ from $h(t) = t\mathbb{1}\lbrace t^{2} \ge c\rbrace = t\tilde{h}(t^{2})$ on $ℝ$); since $Q _ {3} \sim \chi _ {3}^{2}(\theta^{2})$ is absolutely continuous ($ℙ[Q _ {3} = c] = 0$), $𝔼[\widehat{\theta} _ {\mathrm{pms}}] = \theta 𝔼[\mathbb{1}\lbrace Q _ {3} \ge c\rbrace] = \theta(1 - F _ {3}(c, \theta^{2})) = g(\theta)$. Equivalently, direct Gaussian integration of $Z \sim \mathrm{N}(t, 1)$ ($c \gt 0$) using $(z - t)\phi(z - t) = -\phi^{\prime}(z - t)$ yields the explicit $C^{\infty}$ closed form cited in Footnote 3 (Bühlmann and Yu (2002, Proposition 2.2)): $g(t) = \int _ {\vert z\vert \ge \sqrt{c}} z\phi(z - t)\thinspace dz = t\bigl[\Phi(t - \sqrt{c}) + \Phi(-t - \sqrt{c})\bigr] + \phi(t - \sqrt{c}) - \phi(t + \sqrt{c})$, whose derivative $g^{\prime}(t) = \Phi(t - \sqrt{c}) + \Phi(-t - \sqrt{c}) + \sqrt{c}\bigl[\phi(t - \sqrt{c}) + \phi(t + \sqrt{c})\bigr] \gt 0$ is smooth and bounded on $ℝ$ and satisfies $\vert g(t) - t\vert \to 0$ super-exponentially as $\vert t\vert \to \infty$. Conditioning on $\widehat{\theta}$ under $\widehat{\theta}^{\ast} \mid \widehat{\theta} \sim \mathrm{N}(\widehat{\theta}, 1)$ immediately gives $\widehat{\theta} _ {\mathrm{bag}} = 𝔼^{\ast}[h(\widehat{\theta}^{\ast})] = g(\widehat{\theta})$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 628-635; manuscript p. 940-941.

**Note (references).** (1) Bühlmann, Peter and Bin Yu (2002): “Analyzing bagging,” *The Annals of Statistics*, 30, 927-961 . · [DOI 10.1214/aos/1031689014](https://doi.org/10.1214/aos/1031689014)
