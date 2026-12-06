<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch13.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 4 entries (4 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (13.3 estimators as method of moments)

**Depends on:** Definition (13.3 method of moments estimator)

**Statement.**
We now show how most of the estimators discussed so far in the textbook can be written as method of moments estimators.

**Mean**: Set $g _ {i}(\mu)=Y _ {i}-\mu$. The MME is $\widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}$.

**Mean and Variance**: Set

$$
    g _ {i}\left(\mu, \sigma^{2}\right)=\binom{Y _ {i}-\mu}{\left(Y _ {i}-\mu\right)^{2}-\sigma^{2}} .
$$

The MME are $\widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}$ and $\widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-\widehat{\mu}\right)^{2}$.

**OLS**: Set $g _ {i}(\beta)=X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$. The MME is $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$.

**OLS and Variance**: Set

$$
    g _ {i}\left(\beta, \sigma^{2}\right)=\binom{X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)}{\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}-\sigma^{2}} .
$$

The MME is $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ and $\widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right)^{2}$.

**Multivariate Least Squares, vector form**: Set $g _ {i}(\beta)=\bar{X} _ {i}^{\prime}\left(Y _ {i}-\bar{X} _ {i} \beta\right)$. The MME is $\widehat{\beta}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \bar{X} _ {i} Y _ {i}\right)$ which is (11.4).

**Multivariate Least Squares, matrix form**: Set $g _ {i}(𝑩)=\mathop{\mathrm{vec}}\nolimits\left(X _ {i}\left(Y _ {i}^{\prime}-X _ {i}^{\prime} 𝑩\right)\right)$. The MME is $\widehat{𝑩}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}^{\prime}\right)$ which is (11.6).

**Seemingly Unrelated Regression**: Set

$$
    g _ {i}(\beta, \Sigma)=\binom{\bar{X} _ {i} \Sigma^{-1}\left(Y _ {i}-\bar{X} _ {i}^{\prime} \beta\right)}{\mathop{\mathrm{vec}}\nolimits\left(\Sigma-\left(Y _ {i}-\bar{X} _ {i}^{\prime} \beta\right)\left(Y _ {i}-\bar{X} _ {i}^{\prime} \beta\right)^{\prime}\right)} .
$$

The MME is $\widehat{\beta}=\left(\sum _ {i=1}^{n} \bar{X} _ {i} \widehat{\Sigma}^{-1} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \bar{X} _ {i} \widehat{\Sigma}^{-1} Y _ {i}\right)$ and $\widehat{\Sigma}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta}\right)^{\prime}$.

**IV**: Set $g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$. The MME is $\widehat{\beta}=\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀\right)$.

**Generated Regressors**: Set

$$
    g _ {i}(\beta, 𝑨)=\binom{𝑨^{\prime} Z _ {i}\left(Y _ {i}-Z _ {i}^{\prime} 𝑨 \beta\right)}{\mathop{\mathrm{vec}}\nolimits\left(Z _ {i}\left(X _ {i}^{\prime}-Z _ {i}^{\prime} 𝑨\right)\right)} .
$$

The MME is $\widehat{𝑨}=\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)$ and $\widehat{\beta}=\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒁 \widehat{𝑨}\right)^{-1}\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒀\right)$.

**Referenced equations:**

$$
    \widehat{\beta}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right)=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right) . \qquad (11.4)
$$

$$
    \widehat{𝑩}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \cdots, \widehat{\beta} _ {m}\right)=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) . \qquad (11.6)
$$

**Note (printed slip).** In the vector-form Multivariate Least Squares formula, the second factor prints $\sum _ {i=1}^{n} \bar{X} _ {i} Y _ {i}$ with an untransposed regressor matrix; read $\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} Y _ {i}$ as in (11.4).

**Note (addendum).** Mathematical completion: Finite-sample well-posedness and exact equation counting across the nine examples require three qualifications: (1) *Invertibility conditions*: OLS and OLS-with-variance require $𝑿^{\prime}𝑿 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $n \ge k$; note $\widehat{\sigma}^{2} \ge 0$ always, with $\widehat{\sigma}^{2} \gt 0$ when $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿){}$); vector-form Multivariate Least Squares requires $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} \gt 0$; matrix-form Multivariate Least Squares ($\mathop{\mathrm{vec}}\nolimits(X _ {i}(Y _ {i}^{\prime} - X _ {i}^{\prime}𝑩)) = (𝑰 _ {m} \otimes X _ {i})\mathop{\mathrm{vec}}\nolimits(Y _ {i}^{\prime} - X _ {i}^{\prime}𝑩)$ giving $m k$ equations in $m k$ entries of $𝑩 \in ℝ^{k \times m}$) requires $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$; IV requires square nonsingular $\det(𝒁^{\prime}𝑿) \ne 0$; and Generated Regressors ($X _ {i}, \beta \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$, $𝑨 \in ℝ^{\ell \times k}$, a triangular system of $k + \ell k$ equations in $k + \ell k$ unknowns) requires $𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ so $\widehat{𝑨}^{\prime}𝒁^{\prime}𝒁\widehat{𝑨} = 𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿 \gt 0$ (yielding $\widehat{\beta} = \widehat{\beta} _ {2\mathrm{sls}}$). (2) *SUR symmetry redundancy and transpose switch*: In the SUR display, $\bar{X} _ {i}$ switches transpose convention relative to vector-form Multivariate Least Squares ($k \times m$ in $Y _ {i} - \bar{X} _ {i}^{\prime}\beta$ vs $m \times k$ in $Y _ {i} - \bar{X} _ {i}\beta$ above). Moreover, because $\Sigma \in ℝ^{m \times m}$ and $(Y _ {i} - \bar{X} _ {i}^{\prime}\beta)(Y _ {i} - \bar{X} _ {i}^{\prime}\beta)^{\prime}$ are symmetric, $\Sigma$ has only $m(m + 1)/2$ free parameters while $\mathop{\mathrm{vec}}\nolimits(\Sigma - (Y _ {i} - \bar{X} _ {i}^{\prime}\beta)(Y _ {i} - \bar{X} _ {i}^{\prime}\beta)^{\prime})$ writes $m^{2}$ equations with $m(m - 1)/2$ duplicate off-diagonal pairs; a non-redundant just-identified $\ell = k + m(m + 1)/2$ representation replaces $\mathop{\mathrm{vec}}\nolimits$ by the half-vectorization $\mathop{\mathrm{vech}}\nolimits$. (3) *Coupled nonlinear SUR equations*: Unlike OLS-with-variance or Generated Regressors (which solve recursively in closed form), the SUR equations for $(\widehat{\beta}, \widehat{\Sigma})$ are mutually coupled fixed-point equations (matching the Gaussian SUR score equations / iterated FGLS), requiring $\widehat{\Sigma} \gt 0$ ($n \ge m + k _ {\max}$) at the solution and potentially admitting multiple roots in finite samples.

**Note.** Section 13.3 Method of Moments Estimators. Source passage: Ch_13/Ch_13.md, lines 45-87; manuscript p. 415-416.

---

### Example (13.21 exclusion restriction as overidentifying restriction)

**Depends on:** Definition (13.2 moment equation model), Definition (13.2 identification of moment equations)

**Statement.**
For example, take the linear model $Y=\beta _ {1}^{\prime} X _ {1}+\beta _ {2}^{\prime} X _ {2}+e$ with $𝔼\left[X _ {1} e\right]=0$ and $𝔼\left[X _ {2} e\right]=0$. It is possible that $\beta _ {2}=0$ so that the linear equation may be written as $Y=\beta _ {1}^{\prime} X _ {1}+e$. However, it is possible that $\beta _ {2} \neq 0$. In this case it is impossible to find a value of $\beta _ {1}$ such that both $𝔼\left[X _ {1}\left(Y-X _ {1}^{\prime} \beta _ {1}\right)\right]=0$ and $𝔼\left[X _ {2}\left(Y-X _ {1}^{\prime} \beta _ {1}\right)\right]=0$ hold simultaneously. In this sense an exclusion restriction can be seen as an overidentifying restriction.

**Note (addendum).** Mathematical completion: The assertion that when $\beta _ {2} \ne 0$ no $b _ {1} \in ℝ^{k _ {1}}$ can simultaneously satisfy $𝔼[X _ {1}(Y - X _ {1}^{\prime}b _ {1})] = 0$ and $𝔼[X _ {2}(Y - X _ {1}^{\prime}b _ {1})] = 0$ implicitly requires positive definiteness of the joint regressor second-moment matrix $𝑸 _ {XX} := 𝔼[XX^{\prime}] \gt 0$ with blocks $𝑸 _ {rs} := 𝔼[X _ {r}X _ {s}^{\prime}]$ ($r, s \in \lbrace1, 2\rbrace$; `Assumption 7.1`, with $𝔼[Y^{2}], 𝔼\Vert X\Vert^{2} \lt \infty$). Substituting $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + e$ and $𝔼[X _ {1}e] = 0$, $𝔼[X _ {2}e] = 0$ gives $𝔼[X _ {1}(Y - X _ {1}^{\prime}b _ {1})] = 𝑸 _ {11}(\beta _ {1} - b _ {1}) + 𝑸 _ {12}\beta _ {2} = 0 \iff b _ {1} = \beta _ {1} + 𝑸 _ {11}^{-1}𝑸 _ {12}\beta _ {2}$; plugging this unique candidate into the second block yields $𝔼[X _ {2}(Y - X _ {1}^{\prime}b _ {1})] = (𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12})\beta _ {2} = 𝑸 _ {22\cdot 1}\beta _ {2}$. Because $𝑸 _ {XX} \gt 0$ implies the Schur complement $𝑸 _ {22\cdot 1} \gt 0$ (Horn and Johnson (2012, Result (Eq. 7.7.5))), $𝑸 _ {22\cdot 1}\beta _ {2} \ne 0$ for every $\beta _ {2} \ne 0$ (counterexample without $𝑸 _ {XX} \gt 0$: if $X _ {2} = 𝑨^{\prime}X _ {1}$ is collinear with $X _ {1}$, then $𝑸 _ {22\cdot 1} = 0$ and $b _ {1} = \beta _ {1} + 𝑨\beta _ {2}$ solves both moment equations even when $\beta _ {2} \ne 0$).

**Note.** Section 13.21 OverIdentification Test. Source passage: Ch_13/Ch_13.md, lines 649-649; manuscript p. 429.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (13.27 conditional moment models)

**Depends on:** Definition (13.27 conditional moment equation model)

**Statement.**
For example, the linear model $Y=X^{\prime} \beta+e$ with instruments $Z$ falls into this class under the assumption $𝔼[e \mid Z]=0$. In this case $e _ {i}(\beta)=Y _ {i}-X _ {i}^{\prime} \beta$.

It is also helpful to realize that conventional regression models also fall into this class except that in this case $X=Z$. For example, in linear regression $e _ {i}(\beta)=Y _ {i}-X _ {i}^{\prime} \beta$, while in a nonlinear regression model $e _ {i}(\beta)=Y _ {i}-m\left(X _ {i}, \beta\right)$. In a joint model of the conditional expectation $𝔼[Y \mid X=x]=x^{\prime} \beta$ and variance $\mathop{\mathrm{var}}\nolimits[Y \mid X=x]=f(x)^{\prime} \gamma$, then

$$
    e _ {i}(\beta, \gamma)=\left\lbrace\begin{array}{c}
    Y _ {i}-X _ {i}^{\prime} \beta \cr
    \left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}-f\left(X _ {i}\right)^{\prime} \gamma
    \end{array} .\right.
$$

Here $s=2$.

**Note (addendum).** Mathematical completion: In the joint conditional mean and variance system ($s = 2$), well-posedness of $𝔼[e _ {i}(\beta, \gamma) \mid X _ {i}] = 0$ $ℙ$-a.s. requires $𝔼[Y _ {i}^{2} \mid X _ {i}] \lt \infty$ a.s. (guaranteed when $𝔼[Y _ {i}^{2}] \lt \infty$) and Borel measurability of $f(X _ {i})$: at $(\beta _ {0}, \gamma _ {0})$, $𝔼[Y _ {i} - X _ {i}^{\prime}\beta _ {0} \mid X _ {i}] = 0$ a.s. means $𝔼[Y _ {i} \mid X _ {i}] = X _ {i}^{\prime}\beta _ {0}$ a.s., and substituting this into the second coordinate gives $𝔼[(Y _ {i} - X _ {i}^{\prime}\beta _ {0})^{2} - f(X _ {i})^{\prime}\gamma _ {0} \mid X _ {i}] = \mathop{\mathrm{var}}\nolimits[Y _ {i} \mid X _ {i}] - f(X _ {i})^{\prime}\gamma _ {0} = 0$ a.s., which additionally requires $f(X _ {i})^{\prime}\gamma _ {0} \ge 0$ a.s. (and $f(X _ {i})^{\prime}\gamma _ {0} \gt 0$ a.s. for nondegenerate optimal weighting in `Definition (13.27 optimal instrument in conditional moment models)`).

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 847-858; manuscript p. 434.

---

### Example (13.27 optimal instrument in linear IV and regression)

**Depends on:** Definition (13.27 optimal instrument in conditional moment models), Definition (13.8 efficient GMM estimator)

**Statement.**
In the linear model $e _ {i}(\beta)=Y _ {i}-X _ {i}^{\prime} \beta$ note that $R _ {i}=-𝔼\left[X _ {i} \mid Z _ {i}\right]$ and $\sigma _ {i}^{2}=𝔼\left[e _ {i}^{2} \mid Z _ {i}\right]$. This means the optimal instrument is $A _ {i}=\sigma _ {i}^{-2} 𝔼\left[X _ {i} \mid Z _ {i}\right]$. In the case of linear regression $X _ {i}=Z _ {i}$ so $A _ {i}=\sigma _ {i}^{-2} Z _ {i}$. Hence efficient GMM is equivalent to GLS!

In the case of endogenous variables note that the efficient instrument $A _ {i}$ involves the estimation of the conditional mean of $X$ given $Z$. In other words, to get the best instrument for $X$ we need the best conditional mean model for $X$ given $Z$ not just an arbitrary linear projection. The efficient instrument is also inversely proportional to the conditional variance of $e$. This is the same as the GLS estimator; namely that improved efficiency can be obtained if the observations are weighted inversely to the conditional variance of the errors.

**Note (addendum).** Mathematical completion: Well-posedness of $A _ {i} = \sigma _ {i}^{-2}𝔼[X _ {i} \mid Z _ {i}]$ requires $𝔼\Vert X _ {i}\Vert \lt \infty$, strict conditional variance positivity $\sigma _ {i}^{2} = 𝔼[e _ {i}^{2} \mid Z _ {i}] \gt 0$ a.s., and nonsingularity/finiteness of $𝑽 _ {\ast}^{-1} := 𝔼[\sigma _ {i}^{-2}𝔼[X _ {i} \mid Z _ {i}]𝔼[X _ {i} \mid Z _ {i}]^{\prime}] \gt 0$. When $X _ {i} = Z _ {i}$, measurability gives $𝔼[X _ {i} \mid X _ {i}] = X _ {i}$ a.s., so the sample moment equation $n^{-1}\sum _ {i=1}^{n}\sigma _ {i}^{-2}X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta}) = 0$ has exact closed-form solution $\widehat{\beta} _ {\mathrm{gls}} = (\sum _ {i=1}^{n}\sigma _ {i}^{-2}X _ {i}X _ {i}^{\prime})^{-1}(\sum _ {i=1}^{n}\sigma _ {i}^{-2}X _ {i}Y _ {i})$ with asymptotic variance $(𝔼[\sigma _ {i}^{-2}X _ {i}X _ {i}^{\prime}])^{-1}$. With endogenous $X _ {i}$, linear efficient GMM on $Z _ {i}$ attains Chamberlain's bound $𝑽 _ {\ast}$ if and only if $\sigma _ {i}^{-2}𝔼[X _ {i} \mid Z _ {i}] = 𝑪\Omega^{-1}Z _ {i}$ a.s. for a nonsingular $k \times k$ matrix $𝑪$ (for instance when $𝔼[X _ {i} \mid Z _ {i}] = \Gamma^{\prime}Z _ {i}$ is linear and $\sigma _ {i}^{2} \equiv \sigma^{2}$ is constant, where 2SLS is semiparametrically efficient; Newey and McFadden (1994, Section 5.4)).

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 874-876; manuscript p. 435.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
