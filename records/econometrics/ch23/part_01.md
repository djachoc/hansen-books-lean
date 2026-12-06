[Econometrics: records](../README.md) / [`ch23`](../ch23.md) / part 1 of 2

### Definition (23.1 nonlinear regression model)

**Depends on:** none

**Statement.**
A **nonlinear regression model** is a parametric regression function $m(x, \theta)=𝔼[Y \mid X=x]$ which is nonlinear in the parameters $\theta \in \Theta$. We write the model as

$$
    \begin{aligned}
    Y & =m(X, \theta)+e \cr
    𝔼[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of the conditional expectation function $𝔼[Y \mid X]$ requires $𝔼\vert Y\vert \lt \infty$ and Borel measurability of $x \mapsto m(x, \theta)$ for each $\theta \in \Theta$, and the model equations $m(X, \theta _ {0}) = 𝔼[Y \mid X]$ and $𝔼[e \mid X] = 0$ (for $e := Y - m(X, \theta _ {0}){}$) hold $P$-almost surely rather than pointwise on $P _ {X}$-null sets. Formally, $m(x, \theta)$ is linear in the parameters when $m(x, \theta) = g(x)^{\prime}\theta$ for a known measurable map $g : 𝒳 \to ℝ^{k}$ (even if $g(x)$ is nonlinear in $x$), and genuinely nonlinear in $\theta \in \Theta$ when $\lbrace m(\cdot, \theta) : \theta \in \Theta\rbrace$ cannot be represented as an unconstrained linear combination of a fixed finite dictionary of known functions of $x$ (for differentiable models on open $\Theta \subset ℝ^{k}$, $\frac{\partial}{\partial\theta}m(x, \theta)$ varies with $\theta$).

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 7-14; manuscript p. 772.

---

### Definition (23.1 Box-Cox regression model)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
Our first example is the **Box-Cox regression model**. The Box-Cox transformation (Box and Cox, 1964) for a strictly positive variable $x\gt0$ is

$$
    x^{(\lambda)}= \begin{cases}\frac{x^{\lambda}-1}{\lambda}, & \text { if } \lambda \neq 0 \cr \log (x), & \text { if } \lambda=0 .\end{cases} \qquad (23.1)
$$

The Box-Cox transformation continuously nests linear $(\lambda=1)$ and logarithmic $(\lambda=0)$ functions. Figure 23.1(a) displays the Box-Cox transformation (23.1) over $x \in(0,2]$ for $\lambda=2,1,0,0.5,0$, and -1. The parameter $\lambda$ controls the curvature of the function.

The Box-Cox regression model is

$$
    Y=\beta _ {0}+\beta _ {1} X^{(\lambda)}+e
$$

which has parameters $\theta=\left(\beta _ {0}, \beta _ {1}, \lambda\right)$. The regression function is linear in $\left(\beta _ {0}, \beta _ {1}\right)$ but nonlinear in $\lambda$.

**Note (addendum).** Mathematical completion: Requires $X \gt 0$ $P$-almost surely so $X^{\lambda} = \exp(\lambda\log X)$ and $\log X$ are real and finite for all $\lambda \in ℝ$. Expanding $\exp(\lambda\log x) = \sum _ {m=0}^{\infty}\frac{(\lambda\log x)^{m}}{m!}$ yields the power-series representation $x^{(\lambda)} = \sum _ {m=1}^{\infty}\frac{\lambda^{m-1}(\log x)^{m}}{m!}$ for every $(x, \lambda) \in (0, \infty) \times ℝ$, proving that $(x, \lambda) \mapsto x^{(\lambda)}$ is $C^{\infty}$ on $(0, \infty) \times ℝ$ with $\lim _ {\lambda \to 0}\frac{x^{\lambda} - 1}{\lambda} = \log x$, $\frac{\partial}{\partial x}x^{(\lambda)} = x^{\lambda - 1} \gt 0$, and $\frac{\partial^{2}}{\partial x^{2}}x^{(\lambda)} = (\lambda - 1)x^{\lambda - 2}$ (strictly concave in $x$ for ${\lambda \lt 1}$, affine at $\lambda = 1$ since $x^{(1)} = x - 1$, and strictly convex for ${\lambda \gt 1}$). Point identification of $\theta = (\beta _ {0}, \beta _ {1}, \lambda)$ fails in two important cases: if $\beta _ {1} = 0$, $m(x, \beta _ {0}, 0, \lambda) = \beta _ {0}$ does not depend on $\lambda$ so $\lambda$ is unidentified (Davies (1977)); and even if $\beta _ {1} \ne 0$, if $\mathop{\mathrm{supp}}\nolimits(X) = \lbrace x _ {1}, x _ {2}\rbrace$ has at most two positive points, then for every $\lambda \in ℝ$ the linear system $\beta _ {0} + \beta _ {1}x _ {j}^{(\lambda)} = \mu _ {j}$ ($j = 1, 2$) has a unique solution $(\beta _ {0}(\lambda), \beta _ {1}(\lambda))$ since $x _ {1} \ne x _ {2} \implies x _ {1}^{(\lambda)} \ne x _ {2}^{(\lambda)}$, so identification requires $\beta _ {1} \ne 0$ and at least three distinct positive support points of $X$ (Newey and McFadden (1994, Section 2.2)).

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 20-34; manuscript p. 772.

**Note (references).** (1) Box, George E. P. and Dennis R. Cox, (1964): “An analysis of transformations,” *Journal of the Royal Statistical Society, Series B*, 26, 211-252. · [DOI 10.1111/j.2517-6161.1964.tb00553.x](https://doi.org/10.1111/j.2517-6161.1964.tb00553.x) (2) Davies, Robert B. (1977): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 64, 247-254. · [DOI 10.2307/2335690](https://doi.org/10.2307/2335690) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition (23.1 CES production function regression model)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
Our second example is a **Constant Elasticity of Substitution (CES)** production function, which was introduced by Arrow, Chenery, Minhas, and Solow (1961) as a generalization of the popular Cobb-Douglass production function. The CES function for two inputs is

$$
    Y=\left\lbrace\begin{array}{cl}
    A\left(\alpha X _ {1}^{\rho}+(1-\alpha) X _ {2}^{\rho}\right)^{\nu / \rho}, & \text { if } \rho \neq 0 \cr
    A\left(X _ {1}^{\alpha} \mkern0mu X _ {2}^{(1-\alpha)}\right)^{\nu}, & \text { if } \rho=0 .
    \end{array}\right.
$$

where $A$ is heterogeneous (random) productivity, $\nu\gt0, \alpha \in(0,1)$, and $\rho \in(-\infty, 1]$. The coefficient $\nu$ is the elasticity of scale. The coefficient $\alpha$ is the share parameter. The coefficient $\rho$ is a re-writing ${ }^{1}$ of the elasticity of substitution $\sigma$ between the inputs and satisfies $\sigma=1 /(1-\rho)$. The elasticity satisfies ${\sigma\gt1}$ if ${\rho\gt0}$, and ${\sigma\lt1}$ if ${\rho\lt0}$. At $\rho=0$ we obtain the unit elastic Cobb-Douglas function. Setting $\rho=1$ and $\nu=1$ we obtain a linear production function. Taking the limit $\rho \rightarrow-\infty$ we obtain the Leontief production function.

Set $\log A=\beta+e$. The framework implies the regression model

$$
    \log Y=\beta+\frac{\nu}{\rho} \log \left(\alpha X _ {1}^{\rho}+(1-\alpha) X _ {2}^{\rho}\right)+e \qquad (23.3)
$$

with parameters $\theta=(\rho, \nu, \alpha, \beta)$.

**Note (addendum).** Mathematical completion: Well-posedness of (23.3) requires $Y \gt 0$, $X _ {1} \gt 0$, $X _ {2} \gt 0$, and $A \gt 0$ $P$-almost surely (with ${\nu \gt 0}$, $\alpha \in (0, 1)$, and $\rho \in (-\infty, 1]$). Both boundary limits follow rigorously for fixed $x _ {1}, x _ {2} \gt 0$: as ${\rho \to 0}$, $\alpha\exp(\rho\log x _ {1}) + (1 - \alpha)\exp(\rho\log x _ {2}) = 1 + \rho[\alpha\log x _ {1} + (1 - \alpha)\log x _ {2}] + O(\rho^{2})$ implies $\lim _ {\rho \to 0}\frac{\nu}{\rho}\log(\alpha x _ {1}^{\rho} + (1 - \alpha)x _ {2}^{\rho}) = \nu[\alpha\log x _ {1} + (1 - \alpha)\log x _ {2}]$, so extending (23.3) by continuity at $\rho = 0$ makes $\rho \mapsto m(x, \theta)$ $C^{\infty}$ across $\rho = 0$ (whereas the literal ratio $\nu/\rho$ in (23.3) has a removable ${0}/0$ singularity at $\rho = 0$, and $\sigma = (1 - \rho)^{-1} \to +\infty$ as ${\rho \uparrow 1}$); as $\rho \to -\infty$, writing $m _ {\ast} := \min(x _ {1}, x _ {2})$ gives $m _ {\ast} \le (\alpha x _ {1}^{\rho} + (1 - \alpha)x _ {2}^{\rho})^{1/\rho} \le \min(\alpha, 1 - \alpha)^{1/\rho}m _ {\ast}$ for ${\rho \lt 0}$, so $(\alpha x _ {1}^{\rho} + (1 - \alpha)x _ {2}^{\rho})^{\nu/\rho} \to \min(x _ {1}, x _ {2})^{\nu}$ (Leontief). Note also that imposing $𝔼[e \mid X _ {1}, X _ {2}] = 0$ in (23.3) specifies the CEF of $\log Y$ rather than $Y$ (since $𝔼[Y \mid X _ {1}, X _ {2}]$ multiplies $e^{\beta}$ by $𝔼[e^{e} \mid X _ {1}, X _ {2}]$), and identifying $(\rho, \alpha)$ requires ${\nu \gt 0}$, $\alpha \in (0, 1)$, and non-constant input ratio $X _ {1}/X _ {2}$ taking at least three distinct values with positive probability.

**Note.** Footnote 1 notes that parameterizing the regression directly in terms of the elasticity of substitution $\sigma$ rather than $\rho$ is unadvised because it makes the regression function more nonlinear and difficult to optimize. Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 42-59; manuscript p. 772-773.

**Note (references).** (1) Arrow, Kenneth J., Hollis B. Chenery, Bagicha S. Minhas, and Robert M. Solow (1961): “Capital-labor substitution and economic efficiency,” *Review of Economics and Statistics*, 43, 225-250. · [DOI 10.2307/1927286](https://doi.org/10.2307/1927286)

---

### Definition (23.1 regression kink model)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
Our third example is the **regression kink model**. This is essentially a piecewise continuous linear spline where the knot is treated as a free parameter. The model used in our application is the nonlinear AR(1) model

$$
    Y _ {t}=\beta _ {1}\left(X _ {t-1}-c\right) _ {-}+\beta _ {2}\left(X _ {t-1}-c\right) _ {+}+\beta _ {3} Y _ {t-1}+\beta _ {4}+e _ {t} \qquad (23.4)
$$

where $(a) _ {-}$ and $(a) _ {+}$ are the negative-part and positive-part functions, $c$ is the kink point, and the slopes are $\beta _ {1}$ and $\beta _ {2}$ on the two sides of the kink. The parameters are $\theta=\left(\beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4}, c\right)$. The regression function is linear in $\left(\beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4}\right)$ and nonlinear in $c$.

**Note (addendum).** Mathematical completion: For $\beta _ {1}$ and $\beta _ {2}$ in (23.4) to represent the slopes on $\lbrace X _ {t-1} \lt c\rbrace$ and $\lbrace X _ {t-1} \gt c\rbrace$ directly (matching Figure 23.1(b) and $\widehat{\beta} _ {1} \gt 0$ in Table 23.1), $(a) _ {-}$ denotes the signed negative-part function $(a) _ {-} := \min(a, 0) = a\mathbb{1}\lbrace a \lt 0\rbrace \le 0$ (distinct from `Mathlib`'s nonnegative convention $a^{-} = \max(-a, 0) \ge 0$, which would negate $\beta _ {1}$) alongside $(a) _ {+} := \max(a, 0) = a\mathbb{1}\lbrace a \gt 0\rbrace \ge 0$, so $(a) _ {-} + (a) _ {+} = a$ and $(0) _ {-} = (0) _ {+} = 0$. Three properties are essential for formalization: (1) $c \mapsto m(X _ {t-1}, Y _ {t-1}, \theta)$ is globally Lipschitz continuous ($\vert(x - c _ {1}) _ {\pm} - (x - c _ {2}) _ {\pm}\vert \le \vert c _ {1} - c _ {2}\vert$) and continuous at $X _ {t-1} = c$ with value $\beta _ {3}Y _ {t-1} + \beta _ {4}$, but has a kink at $c = X _ {t-1}$ with $\frac{\partial}{\partial c}m = -\beta _ {1}\mathbb{1}\lbrace X _ {t-1} \lt c\rbrace - \beta _ {2}\mathbb{1}\lbrace X _ {t-1} \gt c\rbrace$ for $c \ne X _ {t-1}$, violating samplewise differentiability in `Assumption 23.2` Part 3 when $\beta _ {1} \ne \beta _ {2}$ (asymptotic normality instead uses smoothed population Hessian $𝑸$ when $X _ {t-1}$ has a positive continuous density at $c _ {0}$, as in `Theorem 22.6` and Hansen (2017, Theorem 1)); (2) if $\beta _ {1} = \beta _ {2} = \beta$, $\beta _ {1}(X _ {t-1} - c) _ {-} + \beta _ {2}(X _ {t-1} - c) _ {+} = \beta X _ {t-1} - \beta c$ collapses into the intercept and $c$ is completely unidentified; and (3) because $Y _ {t-1}$ is a lagged dependent variable, observations are weakly dependent time series requiring $\vert\beta _ {3}\vert \lt 1$ and $𝔼[e _ {t} \mid ℱ _ {t-1}] = 0$ rather than i.i.d. sampling.

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 63-69; manuscript p. 773.

**Note (references).** (1) Hansen, Bruce E. (2017): “Regression kink with an unknown threshold,” *Journal of Business and Economic Statistics*, 35, 228-240. · [DOI 10.1080/07350015.2015.1073595](https://doi.org/10.1080/07350015.2015.1073595)

---

### Definition (23.2 correct specification and point identification)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
The regression model $m(x, \theta)$ is **correctly specified** if there exists a parameter value $\theta _ {0}$ such that $m\left(x, \theta _ {0}\right)=𝔼[Y \mid X=x]$. The parameter is **point identified** if $\theta _ {0}$ is unique. In correctly-specified nonlinear regression models the parameter is point identified if there is a unique true parameter.

**Note (addendum).** Mathematical completion: Assuming $𝔼\vert Y\vert \lt \infty$ and Borel measurability of $x \mapsto m(x, \theta)$ for each $\theta \in \Theta$, conditional expectations $𝔼[Y \mid X]$ are uniquely defined only up to $P _ {X}$-null sets, so both concepts must be stated $P _ {X}$-almost surely: the model is correctly specified if there exists $\theta _ {0} \in \Theta$ with $ℙ[m(X, \theta _ {0}) = 𝔼[Y \mid X]] = 1$, and $\theta _ {0}$ is point identified under correct specification if $ℙ[m(X, \theta) \ne m(X, \theta _ {0})] \gt 0$ for every $\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace$ (Newey and McFadden (1994, Section 2.2)). Pointwise distinctness of the deterministic functions $x \mapsto m(x, \theta)$ on $𝒳$ is insufficient if they agree on the support of $X$: for example, $m(x, \theta) = \theta\mathbb{1}\lbrace x \gt 1\rbrace$ on $\Theta = ℝ$ defines distinct functions for every $\theta$, yet if $ℙ[X \le 1] = 1$ then $m(X, \theta) = 0$ a.s. for all $\theta \in ℝ$ and $\theta _ {0}$ is unidentified.

**Note.** Section 23.2 Identification. Source passage: Ch_23/Ch_23.md, lines 75-75; manuscript p. 773.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition (23.2 expected squared error)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 correct specification and point identification)

**Statement.**
Assume $𝔼\left[Y^{2}\right]\lt\infty$. Since the conditional expectation is the best mean-squared predictor it follows that the true parameter $\theta _ {0}$ satisfies the optimization expression

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S(\theta) \qquad (23.5)
$$

where

$$
    S(\theta)=𝔼\left[(Y-m(X, \theta))^{2}\right]
$$

is the expected squared error. This expresses the parameter as a function of the distribution of $(Y, X)$.

**Note (addendum).** Mathematical completion: For arbitrary $\theta \in \Theta$, $S(\theta) = 𝔼[(Y - m(X, \theta))^{2}]$ is always well-defined in $[0, +\infty]$ when $x \mapsto m(x, \theta)$ is Borel measurable, and is finite if and only if $𝔼[m(X, \theta)^{2}] \lt \infty$ (under $𝔼[Y^{2}] \lt \infty$ and correct specification $m(X, \theta _ {0}) = 𝔼[Y \mid X]$ a.s., `Theorem 2.5` and `Theorem 2.6` ensure $𝔼[e^{2}] \lt \infty$ and $𝔼[m(X, \theta _ {0})^{2}] \le 𝔼[Y^{2}] \lt \infty$, while if $𝔼[m(X, \theta)^{2}] = +\infty$ Minkowski's inequality forces $S(\theta) = +\infty \gt S(\theta _ {0}){}$). For any $\theta \in \Theta$ with $𝔼[m(X, \theta)^{2}] \lt \infty$, set $\Delta(X, \theta) := m(X, \theta _ {0}) - m(X, \theta) \in L^{2}(P)$; then $e\Delta(X, \theta) \in L^{1}(P)$ by `Result (Cauchy-Schwarz Inequality B.32)`, and `Theorem 2.2` plus `Theorem 2.3` give $𝔼[e\Delta(X, \theta)] = 𝔼[𝔼[e \mid X]\Delta(X, \theta)] = 0$. Expanding $(Y - m(X, \theta))^{2} = (e + \Delta(X, \theta))^{2}$ yields the exact $L^{2}$-orthogonal decomposition $S(\theta) = 𝔼[e^{2}] + 𝔼[(m(X, \theta _ {0}) - m(X, \theta))^{2}] \ge S(\theta _ {0})$ (matching `Theorem 2.7`), with strict inequality $S(\theta) \gt S(\theta _ {0})$ for all $\theta \ne \theta _ {0}$ if and only if $ℙ[m(X, \theta) \ne m(X, \theta _ {0})] \gt 0$ for all $\theta \ne \theta _ {0}$.

**Note.** Under correct specification and $𝔼[Y^{2}] \lt \infty$, the best mean-squared predictor property of the conditional expectation implies that the true parameter $\theta _ {0}$ minimizes $S(\theta)$ over $\Theta$ as in (23.5). Section 23.2 Identification. Source passage: Ch_23/Ch_23.md, lines 77-89; manuscript p. 773-774.

---

### Definition (23.2 mis-specification and pseudo-true value)

**Depends on:** Definition (23.2 correct specification and point identification), Definition (23.2 expected squared error)

**Statement.**
The regression model is **mis-specified** if there is no $\theta$ such that $m(x, \theta)=𝔼[Y \mid X=x]$. In this case we define the **pseudo-true value** $\theta _ {0}$ as the best-fitting parameter (23.5). It is difficult to give general conditions under which the solution is unique. Hence identification of the pseudo-true value under mis-specification is typically assumed rather than deduced.

**Referenced equations:**

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S(\theta) \qquad (23.5)
$$

**Note (addendum).** Mathematical completion: Let $\mu(X) := 𝔼[Y \mid X]$ and $\eta := Y - \mu(X)$ ($𝔼[\eta \mid X] = 0$, $𝔼[\eta^{2}] \lt \infty$ under $𝔼[Y^{2}] \lt \infty$). For every $\theta \in \Theta$ with $𝔼[m(X, \theta)^{2}] \lt \infty$, `Theorem 2.2` and `Theorem 2.3` give $𝔼[\eta(\mu(X) - m(X, \theta))] = 0$, hence $S(\theta) = 𝔼[\eta^{2}] + 𝔼[(\mu(X) - m(X, \theta))^{2}]$: a pseudo-true parameter $\theta _ {0}$ is therefore a metric $L^{2}(P _ {X})$-projection of $\mu$ onto the nonlinear manifold $ℳ := \lbrace m(\cdot, \theta) : \theta \in \Theta\rbrace \subset L^{2}(P _ {X})$. Existence of at least one minimizer holds when $\Theta$ is nonempty compact and $\theta \mapsto m(X, \theta)$ is a.s. continuous with $\sup _ {\theta \in \Theta}\vert m(X, \theta)\vert \in L^{2}(P)$, whereas uniqueness fails generically because $ℳ$ is non-convex—even if $\theta \mapsto m(\cdot, \theta)$ is injective: for $X \in \lbrace1, 2\rbrace$ with $ℙ[X = 1] = ℙ[X = 2] = 1/2$, $\Theta = [0, \pi/2]$, $m(x, \theta) = (\cos\theta)\mathbb{1}\lbrace x = 1\rbrace + (\sin\theta)\mathbb{1}\lbrace x = 2\rbrace$, and true CEF ${\mu \equiv 0}$, $S(\theta) = 𝔼[\eta^{2}] + \frac{1}{2}(\cos^{2}\theta + \sin^{2}\theta) = 𝔼[\eta^{2}] + \frac{1}{2}$ is constant across $\Theta$, so every $\theta \in [0, \pi/2]$ minimizes $S(\theta)$. Moreover, at an interior pseudo-true $\theta _ {0}$ with $e := Y - m(X, \theta _ {0})$, only the first-order orthogonality $𝔼[m _ {\theta}(X, \theta _ {0})e] = 0$ holds, not $𝔼[e \mid X] = 0$.

**Note.** Section 23.2 Identification. Source passage: Ch_23/Ch_23.md, lines 94-94; manuscript p. 774.

---

### Definition (23.3 nonlinear least squares estimator)

**Depends on:** Definition (23.2 expected squared error)

**Statement.**
The analog estimator of the expected squared error $S(\theta)$ is the sample average of squared errors

$$
    S _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-m\left(X _ {i}, \theta\right)\right)^{2} .
$$

Since $\theta _ {0}$ minimizes $S(\theta)$ its analog estimator minimizes $S _ {n}(\theta)$

$$
    \widehat{\theta} _ {\text {nlls }}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S _ {n}(\theta) .
$$

This is called the **Nonlinear Least Squares (NLLS)** estimator. It includes OLS as the special case when $m\left(X _ {i}, \theta\right)$ is linear in $\theta$. It is an m-estimator with $\rho _ {i}(\theta)=\left(Y _ {i}-m\left(X _ {i}, \theta\right)\right)^{2}$.

As $S _ {n}(\theta)$ is a nonlinear function of $\theta$ in general there is no explicit algebraic expression for the solution $\widehat{\theta} _ {\text {nlls }}$. Instead it is found by numerical minimization. Chapter 12 of *Probability and Statistics for Economists* provides an overview. The NLLS residuals are $\widehat{e} _ {i}=Y _ {i}-m\left(X _ {i}, \widehat{\theta} _ {\text {nlls }}\right)$.

**Note (addendum).** Mathematical completion: When $\Theta \subset ℝ^{k}$ is nonempty compact and $(x, \theta) \mapsto m(x, \theta)$ is Borel measurable in $x$ and continuous in $\theta$ on $\Theta$ a.s., $\theta \mapsto S _ {n}(\theta)$ is continuous on $\Theta$ and the Measurable Maximum Theorem (Jennrich (1969, Lemma 2)) guarantees a Borel-measurable selector $\widehat{\theta} _ {\text{nlls}} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta} S _ {n}(\theta)$ (whereas on non-compact $\Theta = ℝ$, $\mathop{\mathrm{argmin}}\nolimits$ can be empty, e.g. $Y _ {i} \equiv 0$ and $m(x, \theta) = e^{\theta} \gt 0$, where $\inf _ {\theta \in ℝ} S _ {n}(\theta) = 0$ is never attained). For twice-differentiable $m(X _ {i}, \theta)$ with $e _ {i}(\theta) := Y _ {i} - m(X _ {i}, \theta)$, $\frac{1}{2}S _ {n}(\theta)$ has gradient $g _ {n}(\theta) = -n^{-1}\sum _ {i=1}^{n}m _ {\theta}(X _ {i}, \theta)e _ {i}(\theta)$ and exact Newton Hessian $𝑯 _ {n}(\theta) = \widehat{𝑸} _ {n}(\theta) - n^{-1}\sum _ {i=1}^{n}m _ {\theta\theta}(X _ {i}, \theta)e _ {i}(\theta)$, where $\widehat{𝑸} _ {n}(\theta) := n^{-1}\sum _ {i=1}^{n}m _ {\theta}(X _ {i}, \theta)m _ {\theta}(X _ {i}, \theta)^{\prime} \ge 0$. Because the residual-curvature term $-n^{-1}\sum _ {i=1}^{n}m _ {\theta\theta}(X _ {i}, \theta)e _ {i}(\theta)$ can render $𝑯 _ {n}(\theta)$ indefinite away from $\theta _ {0}$ (`hansen_2022_probabilitystatistics :: Procedure (12.6 multivariate Newton minimization)`), the **Gauss–Newton** algorithm omits it—matching its zero population limit under $𝔼[e \mid X] = 0$—and iterates $\theta^{(s+1)} = \theta^{(s)} + \alpha _ {s}[\widehat{𝑸} _ {n}(\theta^{(s)})]^{-1}\bigl(n^{-1}\sum _ {i=1}^{n}m _ {\theta}(X _ {i}, \theta^{(s)})e _ {i}(\theta^{(s)})\bigr)$ (or Levenberg–Marquardt damping $[\widehat{𝑸} _ {n}(\theta^{(s)}) + \lambda _ {s}𝑰 _ {k}]^{-1}$ with $\lambda _ {s} \gt 0$), which guarantees a strict descent direction $g _ {n}(\theta^{(s)})^{\prime}d^{(s)} \lt 0$ whenever $g _ {n}(\theta^{(s)}) \ne 0$ and $[m _ {\theta}(X _ {1}, \theta^{(s)}), \dots, m _ {\theta}(X _ {n}, \theta^{(s)})]$ has full row rank $k$.

**Note.** Section 23.3 Estimation. Source passage: Ch_23/Ch_23.md, lines 98-112; manuscript p. 774.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)

---

### Definition (23.3 nested minimization and concentrated criterion)

**Depends on:** Definition (23.1 Box-Cox regression model), Definition (23.3 nonlinear least squares estimator)

**Statement.**
In some cases, including our first and third examples in Section 23.1, the model $m(x, \theta)$ is linear in most of the parameters. In these cases a computational shortcut is to use **nested minimization** (also known as **concentration** or **profiling**). Take Example 1 (Box-Cox Regression). Given the Box-Cox parameter $\lambda$ the regression is linear. The coefficients $\left(\beta _ {0}, \beta _ {1}\right)$ can be estimated by least squares, obtaining the residuals and sample concentrated average of squared errors $S _ {n}^{\ast}(\lambda)$. The latter can be minimized using one-dimensional methods. The minimizer $\widehat{\lambda}$ is the NLLS estimator of $\lambda$. Given $\widehat{\lambda} _ {\text {nlls }}$, the NLLS coefficient estimators $\left(\widehat{\beta} _ {0}, \widehat{\beta} _ {1}\right)$ are found by OLS regression of $Y _ {i}$ on a constant and $X _ {i}^{(\widehat{\lambda})}$.

**Note (addendum).** Mathematical completion: Formally, for any separable nonlinear regression $m(X _ {i}, \theta) = g(X _ {i}, \gamma)^{\prime}\beta$ on a product parameter space $\Theta = ℝ^{p} \times \Gamma$ with $𝒀 = (Y _ {1}, \dots, Y _ {n})^{\prime}$ and $𝑮(\gamma) = [g(X _ {1}, \gamma), \dots, g(X _ {n}, \gamma)]^{\prime} \in ℝ^{n \times p}$, orthogonal projection onto $\mathop{\mathrm{col}}\nolimits(𝑮(\gamma))$ attains the inner minimum $S _ {n}^{\ast}(\gamma) := \min _ {\beta \in ℝ^{p}} n^{-1}\Vert 𝒀 - 𝑮(\gamma)\beta\Vert _ {2}^{2} = n^{-1}𝒀^{\prime}(𝑰 _ {n} - 𝑷(\gamma))𝒀$ for every $\gamma \in \Gamma$, where $𝑷(\gamma) = 𝑮(\gamma)(𝑮(\gamma)^{\prime}𝑮(\gamma))^{+}𝑮(\gamma)^{\prime}$ (Golub and Pereyra (1973); `hansen_2022_probabilitystatistics :: Result (12.8 principle of nested minimization)`). When $\mathop{\mathrm{rank}}\nolimits(𝑮(\gamma)) = p$ (in Box–Cox, requiring at least two distinct positive $X _ {i}$), $\widehat{\beta}(\gamma) = (𝑮(\gamma)^{\prime}𝑮(\gamma))^{-1}𝑮(\gamma)^{\prime}𝒀$ is unique, and $(\widehat{\beta} _ {\text{nlls}}, \widehat{\gamma} _ {\text{nlls}}) \in \mathop{\mathrm{argmin}}\nolimits _ {(\beta, \gamma) \in ℝ^{p} \times \Gamma} S _ {n}(\beta, \gamma)$ if and only if $\widehat{\gamma} _ {\text{nlls}} \in \mathop{\mathrm{argmin}}\nolimits _ {\gamma \in \Gamma} S _ {n}^{\ast}(\gamma)$ and $\widehat{\beta} _ {\text{nlls}} = \widehat{\beta}(\widehat{\gamma} _ {\text{nlls}})$ (if $\beta$ is restricted to a proper subset $\Theta _ {\beta} \subsetneq ℝ^{p}$, unconstrained OLS valid concentration holds only when $\widehat{\beta}(\widehat{\gamma} _ {\text{nlls}}) \in \Theta _ {\beta}$). Crucially, running OLS of $Y _ {i}$ on $g(X _ {i}, \widehat{\gamma} _ {\text{nlls}})$ recovers the exact NLLS point estimate $\widehat{\beta} _ {\text{nlls}}$ and residuals $\widehat{e} _ {i}$, *not* valid standard errors: treating $\widehat{\gamma} _ {\text{nlls}}$ as fixed omits the cross-derivative block $𝔼[g(X _ {i}, \gamma _ {0})\frac{\partial}{\partial\gamma^{\prime}}(g(X _ {i}, \gamma _ {0})^{\prime}\beta _ {0})]$ in $𝑸$, understating asymptotic variance in smooth models like Box–Cox.

**Note.** Section 23.3 Estimation. Source passage: Ch_23/Ch_23.md, lines 114-114; manuscript p. 774-775.

**Note (references).** (1) Golub, Gene H. and Victor Pereyra (1973): “The differentiation of pseudo-inverses and nonlinear least squares problems whose variables separate,” *SIAM Journal on Numerical Analysis*, 10, 413-432. · [DOI 10.1137/0710036](https://doi.org/10.1137/0710036) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Assumption 23.1

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 expected squared error)

**Regime.** i.i.d. sample $(Y _ {i}, X _ {i})$; $m(X, \theta)$ a.s. continuous on compact $\Theta$; $𝔼[Y^{2}] \lt \infty$; envelope $\vert m(X, \theta)\vert \leq m(X)$ with $𝔼[m(X)^{2}] \lt \infty$; unique minimizer $S(\theta) \gt S(\theta _ {0})$ for $\theta \neq \theta _ {0}$.

**Statement.**
**Assumption 23.1**

1. $\left(Y _ {i}, X _ {i}\right)$ are i.i.d.
2. $m(X, \theta)$ is continuous in $\theta \in \Theta$ with probability one.
3. $𝔼\left[Y^{2}\right]\lt\infty$.
4. $\vert m(X, \theta)\vert \leq m(X)$ with $𝔼\left[m(X)^{2}\right]\lt\infty$.
5. $\Theta$ is compact.
6. For all $\theta \neq \theta _ {0}, S(\theta)\gt S\left(\theta _ {0}\right)$.

**Note (addendum).** Mathematical completion: In `Mathlib`-ready form, `Assumption 23.1` additionally requires $\Theta \subset ℝ^{k}$ to be nonempty compact with $\theta _ {0} \in \Theta$, $x \mapsto m(x, \theta)$ to be Borel measurable for each $\theta \in \Theta$, the dominating function $m(X) \ge 0$ in Part 4 to be measurable with $\sup _ {\theta \in \Theta}\vert m(X, \theta)\vert \le m(X)$ a.s., and Part 2 to hold as *sample-path* continuity $ℙ[\theta \mapsto m(X, \theta) \text{ is continuous on } \Theta] = 1$ (stronger than pointwise continuity at each fixed $\theta$, which holds for $\mathbb{1}\lbrace X \ge \theta\rbrace$ when $X$ is continuous even though every sample path jumps at $\theta = X$). Note that `Assumption 23.1` does *not* assume correct specification $𝔼[e \mid X] = 0$, so `Theorem 23.1` also establishes consistency of $\widehat{\theta} _ {\text{nlls}}$ for the pseudo-true minimizer $\theta _ {0}$ under misspecification whenever Part 6 holds; under correct specification $m(X, \theta _ {0}) = 𝔼[Y \mid X]$ a.s., Part 6 is equivalent to $ℙ[m(X, \theta) \ne m(X, \theta _ {0})] \gt 0$ for all $\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace$.

**Note.** Part 5 (compactness of $\Theta$) simplifies the consistency proof; Part 6 requires $\theta _ {0}$ to uniquely minimize $S(\theta)$. Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 156-163; manuscript p. 777.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NonlinearLeastSquares.lean#L22-L40)

---

### Theorem 23.1

**Depends on:** Definition (23.3 nonlinear least squares estimator), Assumption 23.1, Theorem 22.3, Result (Loève's cr Inequality B.5)

**Regime.** i.i.d. sample; continuous regression function on compact parameter space with square-integrable envelope and unique minimizer; inherited: Assumption 23.1.

**Delivers.** Consistency in probability $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ of the NLLS estimator as $n \to \infty$.

**Statement.**
**Theorem 23.1 Consistency of NLLS Estimator**
If Assumption 23.1 holds then $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (\text{B.5})
$$

**Proof.**
We appeal to Theorem 22.3 which holds under five conditions. Conditions 1, 2, 4, and 5 are satisfied directly by Assumption 23.1, parts 1, 2, 5, and 6. To verify condition 3, observe that by the $c _ {r}$ inequality (B.5) and $\vert m(X, \theta)\vert \leq m(X)$

$$
    (Y-m(X, \theta))^{2} \leq 2 Y^{2}+2 m(X)^{2} .
$$

The right side has finite expectation under Assumptions 23.1, parts 3 and 4. We conclude that $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as stated.

**Note (addendum).** Mathematical completion (valid proof with exact envelope and compactness details): Two details make the reduction to `Theorem 22.3` for $\rho(Y, X, \theta) := (Y - m(X, \theta))^{2}$ completely rigorous: (1) *Exact inequality reference*: equation (B.5) in `Result (Loève's cr Inequality B.5)` applies to $0 \lt r \le 1$ without a prefactor, whereas for $r = 2 \ge 1$ and $m = 2$ terms the factor $2 = 2^{2-1}$ comes from (B.6)–(B.7) of `Result (Loève's cr Inequality B.5)` (equivalently `Result (c2 Inequality B.10)`, $(a - b)^{2} \le 2a^{2} + 2b^{2}$), yielding $0 \le \rho(Y, X, \theta) \le 2Y^{2} + 2m(X, \theta)^{2} \le 2Y^{2} + 2m(X)^{2} =: G(Y, X)$ with $𝔼[G(Y, X)] = 2𝔼[Y^{2}] + 2𝔼[m(X)^{2}] \lt \infty$ by `Assumption 23.1` Parts 3–4; (2) *Carathéodory continuity and measurable selection*: since $\theta \mapsto m(X, \theta)$ is a.s. continuous on compact $\Theta$ (`Assumption 23.1` Parts 2 and 5) and $u \mapsto (Y - u)^{2}$ is continuous, $\theta \mapsto \rho(Y, X, \theta)$ is a.s. continuous on $\Theta$ and admits a measurable minimizer $\widehat{\theta} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta} S _ {n}(\theta)$ (Jennrich (1969, Lemma 2 and Theorem 6)), so `Theorem 22.3` gives $\widehat{\theta} \xrightarrow{p} \theta _ {0}$. Compactness in `Assumption 23.1` Part 5 cannot be dropped without further tail control even when Parts 1–4 and 6 all hold under correct specification: let $X _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Uniform}(0, 1)$, $Y _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Rademacher}(\lbrace\pm 1\rbrace)$ independent of $X _ {i}$, $\Theta = [0, \infty)$, and $m(x, \theta) = \sin(2\pi\theta x)$ ($\theta _ {0} = 0$, $\vert m\vert \le 1$, and $S(\theta) = 1 + \frac{1}{2}(1 - \frac{\sin(4\pi\theta)}{4\pi\theta}) \gt 1 = S(0)$ for all ${\theta \gt 0}$); because $(X _ {1}, \dots, X _ {n})$ are $ℚ$-linearly independent a.s., Kronecker's density theorem gives $\inf _ {\theta \ge 0} S _ {n}(\theta) = 0$ a.s., forcing any approximate NLLS minimizer to diverge to $+\infty$ rather than $\theta _ {0} = 0$ (Wu (1981, Example 1)).

**Note.** Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 167-168; proof lines 473-479; manuscript p. 777.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (2) Wu, Chien-Fu (1981): “Asymptotic theory of nonlinear least squares estimation,” *The Annals of Statistics*, 9, 501-513. · [DOI 10.1214/aos/1176345455](https://doi.org/10.1214/aos/1176345455)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NonlinearLeastSquares.lean#L42-L73)

---

### Definition (23.4 linearized regressor and asymptotic variance matrices)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 expected squared error)

**Statement.**
Set $m _ {\theta}(x, \theta)=\frac{\partial}{\partial \theta} m(x, \theta), m _ {\theta \theta}(x, \theta)=\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} m(x, \theta)$, and $m _ {\theta i}=m _ {\theta}\left(X _ {i}, \theta _ {0}\right)$. Define $𝑸=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime}\right]$ and $\Omega=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime} \mkern0mu e _ {i}^{2}\right]$.

**Note (addendum).** Mathematical completion: For $\theta \in ℝ^{k}$ and scalar $m(x, \theta) \in ℝ$ differentiable twice on an open neighborhood $𝒩$ of $\theta _ {0}$, $m _ {\theta}(x, \theta) \in ℝ^{k}$ is a $k \times 1$ column vector, $m _ {\theta\theta}(x, \theta) \in ℝ^{k \times k}$ is a $k \times k$ Hessian matrix (symmetric when $m(x, \cdot) \in C^{2}(𝒩){}$), and $𝑸, \Omega \in ℝ^{k \times k}$ are symmetric positive semidefinite whenever $𝔼\Vert m _ {\theta i}\Vert^{2} \lt \infty$ and $𝔼[\Vert m _ {\theta i}\Vert^{2}e _ {i}^{2}] \lt \infty$. Note the criterion-scaling convention between Section 23.3 and the proof of `Theorem 23.2`: the unscaled NLLS loss $\rho _ {i}(\theta) = (Y _ {i} - m(X _ {i}, \theta))^{2}$ has score $-2m _ {\theta i}e _ {i}$, expected Hessian ${2}𝑸$ (under $𝔼[e _ {i} \mid X _ {i}] = 0$), and score variance ${4\Omega}$, whereas rescaling to $\frac{1}{2}(Y _ {i} - m(X _ {i}, \theta))^{2}$ gives score $\psi _ {i} = -m _ {\theta i}e _ {i}$, expected Hessian $𝑸$, and score variance $\Omega$; both yield the identical sandwich covariance $𝑽 = (2𝑸)^{-1}(4\Omega)(2𝑸)^{-1} = 𝑸^{-1}\Omega 𝑸^{-1}$.

**Note.** Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 171-171; manuscript p. 777.

---

### Assumption 23.2

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.4 linearized regressor and asymptotic variance matrices)

**Regime.** Correct specification $𝔼[e \mid X] = 0$; $𝔼[Y^{4}] \lt \infty$; twice differentiability and fourth-moment bounds on $m$, $m _ {\theta}$, $m _ {\theta \theta}$ in a neighborhood $𝒩$ of interior point $\theta _ {0} \in \Theta$; positive definite design matrix $𝑸 = 𝔼[m _ {\theta i} m _ {\theta i}^{\prime}] \gt 0$.

**Statement.**
**Assumption 23.2** For some neighborhood $𝒩$ of $\theta _ {0}$,

1. $𝔼[e \mid X]=0$.
2. $𝔼\left[Y^{4}\right]\lt\infty$.
3. $m(x, \theta)$ and $m _ {\theta}(X, \theta)$ are differentiable in $\theta \in 𝒩$.
4. $𝔼\vert m(X, \theta)\vert^{4}\lt\infty, 𝔼\left\Vert m _ {\theta}(X, \theta)\right\Vert^{4}\lt\infty$, and $𝔼\left\Vert m _ {\theta \theta}(X, \theta)\right\Vert^{4}\lt\infty$ for $\theta \in 𝒩$.
5. $𝑸=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime}\right]\gt0$.
6. $\theta _ {0}$ is in the interior of $\Theta$.

**Note (addendum).** Mathematical completion: Pointwise fourth-moment finiteness *for each fixed* $\theta \in 𝒩$ as literally printed in Part 4 is insufficient to justify dominated differentiation under $𝔼[\cdot]$ in (23.10), continuity of $𝑸(\theta)$, or the uniform local $L^{2}$-Lipschitz score envelope $B(Y, X)$ required by `Theorem 22.4` Condition 4 (for $X \sim \mathrm{Uniform}(0, 1)$, $𝒩 = (-1, 1)$, $\theta _ {0} = 0$, and smooth bump $m(x, \theta) = x^{9}\phi((\theta - x)/x^{5})$ with $\phi \in C _ {c}^{\infty}((-1, 1))$ and $\phi''(0) \ne 0$, every fixed $\theta \in 𝒩$ yields bounded derivatives with finite fourth moments, yet $\sup _ {\vert\theta\vert \lt \delta}\vert m _ {\theta\theta}(X, \theta)\vert \ge X^{-1}\vert\phi''(0)\vert \notin L^{1}$ for every ${\delta \gt 0}$). For Lean-4 formalization, strengthen Parts 3–4 on an open ball $B(\theta _ {0}, r _ {0})$ with compact closure $\overline{B}(\theta _ {0}, r _ {0}) \subset 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ so that $\theta \mapsto m(X, \theta)$ is $C^{2}(\overline{B}(\theta _ {0}, r _ {0}))$ a.s. and the local supremum envelopes $M _ {0}(X) := \sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\vert m(X, \theta)\vert$, $M _ {1}(X) := \sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert m _ {\theta}(X, \theta)\Vert$, and $M _ {2}(X) := \sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert m _ {\theta\theta}(X, \theta)\Vert$ satisfy $𝔼[M _ {0}(X)^{4} + M _ {1}(X)^{4} + M _ {2}(X)^{4}] \lt \infty$. Also note that dropping Part 5 ($𝑸 \gt 0$) breaks $\sqrt{n}$-normality even under global identification ($Y _ {i} = \theta^{3} + e _ {i}$, $e _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ at $\theta _ {0} = 0$ has $𝑸 = 0$ and $n^{1/6}\widehat{\theta} \xrightarrow{d} \mathrm{N}(0, 1)^{1/3}$), while dropping Part 6 ($\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta){}$) produces non-normal boundary projections ($Y _ {i} = \theta + e _ {i}$ on $\Theta = [0, 1]$ at $\theta _ {0} = 0$ gives $\sqrt{n}\widehat{\theta} \xrightarrow{d} \max(\mathrm{N}(0, 1), 0){}$).

**Note.** Part 1 imposes correct specification; Part 5 requires the linearized regressor $m _ {\theta i}$ to have a positive definite second-moment matrix $𝑸$; Part 6 requires $\theta _ {0}$ to lie in the interior of $\Theta$. Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 173-180; manuscript p. 777.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NonlinearLeastSquares.lean#L82-L100)

---

### Theorem 23.2

**Depends on:** Definition (23.3 nonlinear least squares estimator), Assumption 23.1, Theorem 23.1, Definition (23.4 linearized regressor and asymptotic variance matrices), Assumption 23.2, Theorem 22.4, Result (Cauchy-Schwarz Inequality B.32)

**Regime.** i.i.d. sample; correctly specified twice-differentiable nonlinear regression with fourth-moment bounds, positive definite $𝑸$, and interior identified parameter $\theta _ {0}$; inherited: Assumption 23.1, Assumption 23.2.

**Delivers.** Asymptotic normality $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ with sandwich covariance matrix $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1}$.

**Statement.**
**Theorem 23.2 Asymptotic Normality of NLLS Estimator**
If Assumptions 23.1 and 23.2 hold then $\sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ as $n \rightarrow \infty$, where $𝑽=𝑸^{-1} \Omega 𝑸^{-1}$.

**Referenced equations:**

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.**
We appeal to Theorem 22.4 which holds under five conditions (in addition to consistency, which was established in Theorem 23.1). It is convenient to rescale the criterion so that $\rho _ {i}(\theta)=\frac{1}{2}\left(Y _ {i}-m\left(X _ {i}, \theta\right)\right)^{2}$. Then $\psi _ {i}=-m _ {\theta i} e _ {i}$.

To show condition 1, by the Cauchy-Schwarz inequality (B.32) and Assumption 23.2.2 and 23.2.4

$$
    𝔼\left\Vert\psi _ {i}\right\Vert^{2}=𝔼\left\Vert m _ {\theta i} e _ {i}\right\Vert^{2} \leq\left(𝔼\left\Vert m _ {\theta i}\right\Vert^{4} 𝔼\left[e _ {i}^{4}\right]\right)^{1 / 2}\lt\infty .
$$

We next show condition 3. Using Assumption 23.2.1, we calculate that

$$
    S(\theta)=𝔼\left[\rho _ {i}(\theta)\right]=\frac{1}{2} 𝔼\left[e^{2}\right]+\frac{1}{2} 𝔼\left[\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)^{2}\right] .
$$

Thus

$$
    \psi(\theta)=\frac{\partial}{\partial \theta} S(\theta)=-𝔼\left[m _ {\theta}(X, \theta)\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)\right]
$$

with derivative

$$
    \begin{aligned}
    𝑸(\theta) & =-\frac{\partial}{\partial \theta^{\prime}} 𝔼\left[m _ {\theta}(X, \theta)\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)\right] \cr
    & =𝔼\left[m _ {\theta}(X, \theta) m _ {\theta}(X, \theta)^{\prime}\right]-𝔼\left[m _ {\theta \theta}\left(X, \theta _ {0}\right)\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)\right] . \qquad (23.10)
    \end{aligned}
$$

This exists and is continuous for $\theta \in 𝒩$ under Assumption 23.2.4.

Evaluating (23.10) at $\theta _ {0}$ we obtain

$$
    𝑸=𝑸\left(\theta _ {0}\right)=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime}\right]\gt0
$$

under Assumption 23.2.5. This verifies condition 2.

Condition 4 holds if $\psi(Y, X, \theta)=m _ {\theta}(X, \theta)(Y-m(X, \theta))$ is Lipschitz-continuous in $\theta \in 𝒩$. This holds because both $m _ {\theta}(X, \theta)$ and $m(X, \theta)$ are differentiable in the compact set $\theta \in 𝒩$, and bounded fourth moments (Assumptions 23.2.2 and 23.2.4) implies that the Lipschitz bound for $\psi(Y, X, \theta)$ has a finite second moment.

Condition 5 is implied by Assumption 23.2.6.

Together, the five conditions of Theorem 22.4 are satisfied and the stated result follows.

**Note (printed slip).** In the proof, equation (23.10) prints $m _ {\theta \theta}(X, \theta _ {0})$ in the second expectation on the right-hand side; differentiating $m _ {\theta}(X, \theta)$ with respect to $\theta^{\prime}$ yields $m _ {\theta \theta}(X, \theta)$.

**Note (addendum).** Mathematical completion (complete derivation via `Theorem 22.4`, misspecification Hessian, and homoskedastic case): Under `Assumption 23.1` and the local supremum-envelope form of `Assumption 23.2` on $\overline{B}(\theta _ {0}, r _ {0}) \subset 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ ($m(X, \cdot) \in C^{2}(\overline{B}(\theta _ {0}, r _ {0}))$ a.s. and $M _ {0}, M _ {1}, M _ {2} \in L^{4}(P){}$), set $\rho(Y, X, \theta) := \frac{1}{2}(Y - m(X, \theta))^{2}$, so $\psi(Y, X, \theta) = \nabla _ {\theta}\rho(Y, X, \theta) = -m _ {\theta}(X, \theta)(Y - m(X, \theta))$ (note that the Condition 4 sentence of the book's proof, manuscript p. 787, omits the leading minus sign in $\psi(Y, X, \theta)$, which does not affect the Lipschitz modulus) and $\nabla _ {\theta}^{2}\rho(Y, X, \theta) = m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime} - m _ {\theta\theta}(X, \theta)(Y - m(X, \theta))$. (1) *Score moments*: By (B.7) of `Result (Loève's cr Inequality B.5)` with $r = 4$, $𝔼[e _ {i}^{4}] \le 8𝔼[Y _ {i}^{4}] + 8𝔼\vert m(X _ {i}, \theta _ {0})\vert^{4} \lt \infty$, so `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\Vert\psi _ {i}\Vert^{2} \le (𝔼\Vert m _ {\theta i}\Vert^{4}𝔼[e _ {i}^{4}])^{1/2} \lt \infty$, while `Assumption 23.2` Part 1 ($𝔼[e _ {i} \mid X _ {i}] = 0$) and `Theorem 2.2`–`Theorem 2.3` give $𝔼[\psi _ {i}] = -𝔼[m _ {\theta i}𝔼[e _ {i} \mid X _ {i}]] = 0$ and $\mathop{\mathrm{var}}\nolimits[\psi _ {i}] = \Omega$. (2) *Dominated differentiation and Hessian*: On $\overline{B}(\theta _ {0}, r _ {0})$, $\Vert\psi(Y, X, \theta)\Vert \le M _ {1}(X)(\vert Y\vert + M _ {0}(X)) \in L^{2} \subset L^{1}$ and $\Vert\nabla _ {\theta}^{2}\rho(Y, X, \theta)\Vert \le M _ {1}(X)^{2} + M _ {2}(X)(\vert Y\vert + M _ {0}(X)) \in L^{2} \subset L^{1}$. By Newey and McFadden (1994, Lemma 3.6), differentiation commutes twice with $𝔼[\cdot]$ on $B(\theta _ {0}, r _ {0})$ and $𝑸(\theta) = 𝔼[m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime}] - 𝔼[m _ {\theta\theta}(X, \theta)(Y - m(X, \theta))]$ is continuous by DCT. Under `Assumption 23.2` Part 1 ($Y = m(X, \theta _ {0}) + e$ with $𝔼[e \mid X] = 0$), $𝔼[m _ {\theta\theta}(X, \theta)e] = 𝔼[m _ {\theta\theta}(X, \theta)𝔼[e \mid X]] = 0$, yielding the corrected (23.10) with $m _ {\theta\theta}(X, \theta)$ and $𝑸(\theta _ {0}) = 𝔼[m _ {\theta i}m _ {\theta i}^{\prime}] = 𝑸 \gt 0$ because $-𝔼[m _ {\theta\theta}(X, \theta _ {0})e] = 0$ vanishes; by contrast, under *misspecification* ($m(X, \theta _ {0}) \ne 𝔼[Y \mid X]$, dropping `Assumption 23.2` Part 1), this second-derivative correction survives as $𝑸 _ {\text{mis}} = 𝔼[m _ {\theta i}m _ {\theta i}^{\prime} - m _ {\theta\theta}(X _ {i}, \theta _ {0})e _ {i}]$ (White (1982b); Newey and McFadden (1994, Section 4.2)), giving $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑸 _ {\text{mis}}^{-1}\Omega 𝑸 _ {\text{mis}}^{-1})$ when $𝑸 _ {\text{mis}} \gt 0$. (3) *Lipschitz score condition*: By the Mean Value Theorem on convex $\overline{B}(\theta _ {0}, r _ {0})$, $\Vert\psi(Y, X, \theta _ {1}) - \psi(Y, X, \theta _ {2})\Vert \le B(Y, X)\Vert\theta _ {1} - \theta _ {2}\Vert$ with $B(Y, X) := M _ {1}(X)^{2} + M _ {2}(X)(\vert Y\vert + M _ {0}(X))$ satisfying $𝔼[B(Y, X)^{2}] \le 2𝔼[M _ {1}(X)^{4}] + 2(𝔼[M _ {2}(X)^{4}])^{1/2}(8𝔼[Y^{4}] + 8𝔼[M _ {0}(X)^{4}])^{1/2} \lt \infty$. Thus `Theorem 23.1` and `Theorem 22.4` yield $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$ (with influence function $𝑸^{-1}m _ {\theta i}e _ {i}$, Jennrich (1969, Theorem 7)); under conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$ a.s., $\Omega = 𝔼[m _ {\theta i}m _ {\theta i}^{\prime}𝔼[e _ {i}^{2} \mid X _ {i}]] = \sigma^{2}𝑸$ reduces $𝑽$ to $\sigma^{2}𝑸^{-1}$.

**Note.** Under conditional homoskedasticity $𝔼[e^{2} \mid X] = \sigma^{2}$, $\Omega = \sigma^{2}𝑸$ and the asymptotic covariance matrix simplifies to $𝑽 = \sigma^{2}𝑸^{-1}$. Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 184-185; proof lines 481-524; manuscript p. 778.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NLLSNormality.lean#L13-L132)

---

[Next part](part_02.md)
