[Econometrics: records](../README.md) / [`ch25`](../ch25.md) / part 1 of 3

### Definition (25.2 response probability)

**Depends on:** none

**Statement.**
Let ( $Y, X$ ) be random with $Y \in\lbrace0,1\rbrace$ and $X \in ℝ^{k}$. The **response probability** of $Y$ with respect to $X$ is

$$
    P(x)=ℙ[Y=1 \mid X=x]=𝔼[Y \mid X=x] .
$$

The response probability completely describes the conditional distribution.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, let $Y : \Omega \to \lbrace0, 1\rbrace$ and $X : \Omega \to ℝ^{k}$ be Borel measurable. Because $0 \le Y \le 1$ implies $Y \in L^{p}(ℙ)$ for every $1 \le p \le \infty$ (`Integrable Y`), the conditional expectation $𝔼[Y \mid \sigma(X)]$ exists (`Theorem 2.1`) and admits a Borel-measurable version $P : ℝ^{k} \to [0, 1]$ unique up to $ℙ _ {X}$-null sets such that $P(X) = 𝔼[\mathbb{1}\lbrace Y = 1\rbrace \mid X] = ℙ[Y = 1 \mid X]$ $ℙ$-a.s. Since $Y \in \lbrace0, 1\rbrace$ $ℙ$-a.s. implies $ℙ[Y = 0 \mid X = x] = 1 - P(x)$ for $ℙ _ {X}$-a.e. $x \in ℝ^{k}$, $P(x)$ uniquely determines the regular conditional distribution of $Y$ given $X = x$ as the Markov kernel $\kappa(x, B) = P(x)\mathbb{1} _ {B}(1) + (1 - P(x))\mathbb{1} _ {B}(0)$ ($\mathop{\mathrm{Bernoulli}}\nolimits(P(x)){}$) for all $B \in ℬ(ℝ)$.

**Note.** Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 17-23; manuscript p. 811.

---

### Definition (25.2 marginal effect)

**Depends on:** Definition (25.2 response probability)

**Statement.**
The **marginal effect** is

$$
    \frac{\partial}{\partial x} P(x)=\frac{\partial}{\partial x} ℙ[Y=1 \mid X=x]=\frac{\partial}{\partial x} 𝔼[Y \mid X=x] .
$$

This equals the regression derivative. Economic applications often focus on the marginal effect.

**Note (addendum).** Mathematical completion: Well-definedness of the $k \times 1$ gradient $\frac{\partial}{\partial x}P(x)$ at $x \in ℝ^{k}$ requires $x$ to lie in the interior of the support of $X$, a distinguished smooth representative $P : U \to [0, 1]$ differentiable at $x$ on an open neighborhood $U \subset ℝ^{k}$ (since conditional expectations are otherwise defined only $ℙ _ {X}$-a.e.), and functionally independent continuous coordinates of $X$. When a regressor $X _ {j} \in \lbrace0, 1\rbrace$ is binary/discrete, the partial derivative $\partial P(x)/\partial x _ {j}$ does not exist on ${\lbrace0, 1\rbrace}$ and the economically meaningful marginal effect is the finite difference $\Delta _ {j}P(x _ {-j}) := P(x _ {-j}, x _ {j} = 1) - P(x _ {-j}, x _ {j} = 0)$; similarly, if $X = x(W)$ contains deterministic nonlinear transformations (such as $(W, W^{2})^{\prime}$) or a constant intercept $X _ {1} \equiv 1$, the covariate marginal effect is the total derivative $dP(x(w))/dw = (Dx(w))^{\prime}\nabla P(x(w))$ rather than a ceteris paribus partial derivative off the support manifold.

**Note.** Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 24-30; manuscript p. 811.

---

### Result (25.2 regression representation of binary choice)

**Depends on:** Definition (25.2 response probability)

**Regime.** random pair (Y, X) with binary outcome Y in {0, 1} and X in R^k

**Delivers.** regression decomposition Y = P(X) + e with E[e &#124; X] = 0, two-point conditional distribution of e, and conditional variance var[e &#124; X] = P(X)(1 - P(X))

**Statement.**
The variables satisfy the regression framework

$$
    \begin{aligned}
    Y & =P(X)+e \cr
    𝔼[e \mid X] & =0 .
    \end{aligned}
$$

The error $e$ is not "classical". It has the two-point conditional distribution

$$
    e=\left\lbrace\begin{array}{cc}
    1-P(X), & \text { with probability } P(X) \cr
    -P(X), & \text { with probability } 1-P(X) .
    \end{array}\right. \qquad (25.1)
$$

It is also highly heteroskedastic with conditional variance

$$
    \mathop{\mathrm{var}}\nolimits[e \mid X]=P(X)(1-P(X)) . \qquad (25.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (25.1) and (25.2)): Let $Y \in \lbrace0, 1\rbrace$ a.s. and $P(X) := 𝔼[Y \mid X] \in [0, 1]$ a.s. (`Integrable Y` holds since $\vert Y\vert \le 1$). Defining $e := Y - P(X)$ gives $Y = P(X) + e$, and $\sigma(X)$-measurability of $P(X)$ with linearity of conditional expectation (`Theorem 2.3`) yields $𝔼[e \mid X] = 𝔼[Y \mid X] - P(X) = 0$ a.s. Because $\lbrace Y = 1\rbrace$ and $\lbrace Y = 0\rbrace$ partition $\Omega$ up to a $ℙ$-null set, $e = 1 - P(X)$ on $\lbrace Y = 1\rbrace$ (conditional probability $ℙ[Y = 1 \mid X] = 𝔼[Y \mid X] = P(X)$ a.s.) and $e = -P(X)$ on $\lbrace Y = 0\rbrace$ (conditional probability $ℙ[Y = 0 \mid X] = 1 - P(X)$ a.s.), establishing (25.1) (degenerating to a point mass at ${0}$ where $P(X) \in \lbrace0, 1\rbrace$). Since $\vert e\vert \le 1$ implies $e^{2} \in L^{1}(ℙ)$, summing over (25.1) (or using $Y^{2} = Y$ a.s.) gives $\mathop{\mathrm{var}}\nolimits[e \mid X]$ ${} = 𝔼[e^{2} \mid X] - (𝔼[e \mid X])^{2}$ ${} = (1 - P(X))^{2}P(X) + (-P(X))^{2}(1 - P(X))$ ${} = P(X)(1 - P(X))[(1 - P(X)) + P(X)]$ ${} = P(X)(1 - P(X))$ a.s. (`hansen_2022_probabilitystatistics :: Result (3.2 Bernoulli moments)`), establishing (25.2). Note that $\mathop{\mathrm{var}}\nolimits[e \mid X] \in [0, 1/4]$ is non-constant unless $P(X) \in \lbrace p _ {0}, 1 - p _ {0}\rbrace$ a.s. for a constant $p _ {0} \in [0, 1]$, and $e$ is never independent of $X$ unless $P(X)$ is constant a.s. because the conditional support $\lbrace1 - P(X), -P(X)\rbrace$ shifts with $P(X)$.

**Note.** Verification of (25.1) and (25.2) is posed in Exercise 25.3 (marked UNVERIFIED). Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 39-61; manuscript p. 812.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L686-L723)

---

### Definition (25.3 linear probability model)

**Depends on:** Definition (25.2 response probability), Definition (25.2 marginal effect)

**Statement.**
**Linear Probability Model**: $P(x)=x^{\prime} \beta$ where $\beta$ is a coefficient vector. In this model the response probability is a linear function of the regressors. The linear probability model has the advantage that it
is simple to interpret. The coefficients $\beta$ equal the marginal effects (when $X$ does not include nonlinear transformations). Since the response probability equals the conditional mean this model equals the linear regression model. Linearity means that estimation is simple as least squares can be used to estimate the coefficients. In more complicated settings (e.g. panel data with fixed effects or endogenous variables with instruments) standard estimators can be employed.

A disadvantage of the linear probability model is that it does not respect the [0,1] boundary. Fitted and predicted values from estimated linear probability models frequently violate these boundaries producing nonsense results.

**Note (addendum).** Mathematical completion: Because $P(X) = ℙ[Y = 1 \mid X] \in [0, 1]$ must hold $ℙ _ {X}$-a.s., the linear probability model $P(x) = x^{\prime}\beta$ is distributionally coherent as a true conditional probability law only if the support of $X$ satisfies $ℙ[0 \le X^{\prime}\beta \le 1] = 1$; in particular, if the slope subvector $\beta _ {-1} \ne 0$ and $X _ {-1}^{\prime}\beta _ {-1}$ has unbounded support (for example, any nondegenerate normal regressor), then $ℙ[X^{\prime}\beta \notin [0, 1]] \gt 0$ so exact global linearity is mathematically impossible. Under misspecification with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼[XX^{\prime}] \gt 0$, least squares estimates the best linear predictor $\beta _ {\mathrm{LP}} = (𝔼[XX^{\prime}])^{-1}𝔼[XY] = (𝔼[XX^{\prime}])^{-1}𝔼[XP(X)]$ (`Theorem 2.9`), and because $𝔼[(Y - X^{\prime}\beta _ {\mathrm{LP}})^{2} \mid X] = P(X)(1 - P(X)) + (P(X) - X^{\prime}\beta _ {\mathrm{LP}})^{2}$ varies with $X$, Eicker–Huber–White heteroskedasticity-robust standard errors (`Theorem 7.3`) are required for valid asymptotic inference.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 69-72; manuscript p. 812-813.

---

### Definition (25.3 binary choice index model)

**Depends on:** Definition (25.2 response probability), Definition (25.2 marginal effect)

**Statement.**
**Index Models**: $P(x)=G\left(x^{\prime} \beta\right)$ where $G(u)$ is a **link** function and $\beta$ is a coefficient vector. This framework is also called a **single index** model where $x^{\prime} \beta$ is a **linear index** function. In binary choice models $G(u)$ is distribution function which respects the probability bounds $0 \leq G(u) \leq 1$. In economic applications $G(u)$ is typically the normal or logistic distribution function, both of which are symmetric about zero so that $G(-u)=1-G(u)$. We assume throughout this chapter that this symmetry condition holds. Let $g(u)=\frac{\partial}{\partial u} G(u)$ denote the density function of $G(u)$. In an index model the marginal effect function is

$$
    \frac{\partial}{\partial x} P(x)=\beta g\left(x^{\prime} \beta\right) .
$$

Index models are only slightly more complicated than the linear probability model but have the advantage of respecting the [0,1] boundary. The two most common index models are the probit and logit.

**Note (addendum).** Mathematical completion: Let $G : ℝ \to [0, 1]$ be a cumulative distribution function satisfying the zero-symmetry identity $G(-u) = 1 - G(u)$ for all $u \in ℝ$. Because right-continuity of $G$ gives $ℙ[e = u] = G(u) - G(u-) = G(u) - (1 - ℙ[e \ge -u])$ while $e \stackrel{d}{=} -e$ implies $ℙ[e \lt u] = ℙ[e \gt -u] = 1 - G(-u)$, requiring $G(-u) = 1 - G(u)$ at every $u \in ℝ$ automatically forces $G(u-) = G(u)$ everywhere (no atoms, with $G(0) = 1/2$); when $G$ is differentiable on $ℝ$ with density $g(u) = G^{\prime}(u) \ge 0$, differentiating $G(-u) = 1 - G(u)$ yields $-g(-u) = -g(u)$, so $g$ is even ($g(-u) = g(u){}$). By the chain rule, $\frac{\partial}{\partial x}G(x^{\prime}\beta) = \beta g(x^{\prime}\beta)$ holds for continuously varying, functionally independent coordinates of $x$ (excluding the constant intercept coordinate $x _ {1} \equiv 1$ and binary indicators).

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 78-84; manuscript p. 813.

---

### Definition (25.3 probit model)

**Depends on:** Definition (25.3 binary choice index model)

**Statement.**
**Probit Model**: $P(x)=\Phi\left(x^{\prime} \beta\right)$ where $\Phi(u)$ is the standard normal distribution function. This is a traditional workhorse model for binary choice analysis. It is simple, easy to use, easy to interpret, and is based on the classical normal distribution.

**Note (addendum).** Mathematical completion: Here $\Phi(u) = \int _ {-\infty}^{u}\phi(t)\thinspace dt$ with $\phi(t) = (2\pi)^{-1/2}\exp(-t^{2}/2)$ (`hansen_2022_probabilitystatistics :: Definition (3.12 standard normal and scaled density notation)`) is a $C^{\infty}$ strictly increasing diffeomorphism from $ℝ$ onto the open interval $(0, 1)$, satisfying $\Phi^{\prime}(u) = \phi(u) \gt 0$, $\lim _ {u \to -\infty}\Phi(u) = 0$, $\lim _ {u \to +\infty}\Phi(u) = 1$, and $\Phi(-u) = 1 - \Phi(u)$ for all $u \in ℝ$; hence $0 \lt \Phi(x^{\prime}\beta) \lt 1$ strictly for every $x, \beta \in ℝ^{k}$.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 86-86; manuscript p. 813.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (25.3 logit model)

**Depends on:** Definition (25.3 binary choice index model)

**Statement.**
**Logit Model**: $P(x)=\Lambda\left(x^{\prime} \beta\right)$ where $\Lambda(u)=(1+\exp (-u))^{-1}$ is the logistic distribution function. This is an alternative workhorse model for binary choice analysis. The logistic and normal distribution functions (appropriately scaled) have similar shapes so the probit and logit models typically produce similar estimates for the response probabilities and marginal effects. One advantage of the logit model is that the distribution function is available in closed form which speeds computation.

**Note (addendum).** Mathematical completion: The logistic distribution function $\Lambda(u) = (1 + e^{-u})^{-1}$ (`hansen_2022_probabilitystatistics :: Definition (3.15 logistic distribution)`) is a $C^{\infty}$ strictly increasing diffeomorphism from $ℝ$ onto $(0, 1)$ with closed-form log-odds inverse $\Lambda^{-1}(p) = \log(p/(1 - p))$ for $p \in (0, 1)$ (so $\log(P(x)/(1 - P(x))) = x^{\prime}\beta$ is affine in $x$), symmetry $\Lambda(-u) = (1 + e^{u})^{-1} = e^{-u}/(1 + e^{-u}) = 1 - \Lambda(u)$, strictly positive density $\Lambda^{\prime}(u) = \Lambda(u)(1 - \Lambda(u)) \in (0, 1/4]$, mean ${0}$, and variance $\pi^{2}/3$ (`hansen_2022_probabilitystatistics :: Result (3.15 logistic moments)`).

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 88-88; manuscript p. 813.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (25.3 linear series model)

**Depends on:** Definition (25.2 response probability), Definition (25.3 linear probability model)

**Statement.**
**Linear Series Model**: $P(x)=x _ {K}^{\prime} \beta _ {K}$ where $x _ {K}=x _ {K}(x)$ is a vector of transformations of $x$ and $\beta _ {K}$ is a coefficient vector. A series expansion has the ability to approximate any continuous function including the response probability $P(x)$. The advantage of a linear series model is that its linear form allows the application of linear econometric methods. It is not guaranteed, however, to be boundary-respecting.

**Note (addendum).** Mathematical completion: Uniform series approximation $\lim _ {K \to \infty}\sup _ {x \in 𝒳}\vert P(x) - x _ {K}(x)^{\prime}\beta _ {K}\vert = 0$ for arbitrary continuous $P \in C(𝒳)$ (by the Stone–Weierstrass theorem for polynomials, splines, or trigonometric bases whose span is dense in $(C(𝒳), \Vert\cdot\Vert _ {\infty}){}$) requires the regressor support $𝒳 \subset ℝ^{k}$ to be compact: on an unbounded support such as $𝒳 = ℝ^{k}$, any nonconstant polynomial $x _ {K}(x)^{\prime}\beta _ {K}$ satisfies $\sup _ {x \in ℝ^{k}}\vert x _ {K}(x)^{\prime}\beta _ {K}\vert = +\infty$, violating $[0, 1]$ and failing uniform approximation. Even on compact $𝒳$ when $\sup _ {x \in 𝒳}\vert P(x) - x _ {K}(x)^{\prime}\beta _ {K}\vert \lt \varepsilon$, if $P(x _ {0}) \in \lbrace0, 1\rbrace$ at some $x _ {0} \in 𝒳$ then $x _ {K}(x _ {0})^{\prime}\beta _ {K}$ can still fall outside $[0, 1]$ in $\text{finite-}K$ or finite-sample fits.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 90-90; manuscript p. 813.

---

### Definition (25.3 index series model)

**Depends on:** Definition (25.2 response probability), Definition (25.3 binary choice index model)

**Statement.**
**Index Series Model**: $P(x)=G\left(x _ {K}^{\prime} \beta _ {K}\right)$ where $G(u)$ is a distribution function (either normal or logistic in practice), $x _ {K}=x _ {K}(x)$ is a vector of transformations of $x$, and $\beta _ {K}$ is a coefficient vector. A series expansion has the ability to approximate any continuous function including the transformed response probability $G^{-1}(p(x))$. This means that the index series model has the ability to approximate any continuous response probability. In addition, the model is boundary-respecting.

**Note (addendum).** Mathematical completion: Because $G : ℝ \to (0, 1)$ (for $G = \Phi$ or $G = \Lambda$) maps onto the open interval $(0, 1)$ with $\lim _ {p \downarrow 0}G^{-1}(p) = -\infty$ and $\lim _ {p \uparrow 1}G^{-1}(p) = +\infty$, the transformed target $x \mapsto G^{-1}(P(x))$ (printed as $G^{-1}(p(x)){}$) is finite and continuous on a compact support $𝒳 \subset ℝ^{k}$ if and only if $P \in C(𝒳)$ is strictly bounded away from the boundaries, i.e., $\underline{p} \le P(x) \le 1 - \underline{p}$ on $𝒳$ for some $\underline{p} \in (0, 1/2]$. Nevertheless, if $P : 𝒳 \to [0, 1]$ is continuous on compact $𝒳$ and touches ${0}$ or ${1}$, $G(x _ {K}(x)^{\prime}\beta _ {K})$ still approximates $P$ uniformly whenever $\mathop{\mathrm{span}}\nolimits\lbrace x _ {K}\rbrace _ {K \ge 1}$ is dense in $C(𝒳)$ and $\Vert g\Vert _ {\infty} \lt \infty$: for any $\varepsilon \in (0, 1)$, clipping $P _ {\varepsilon}(x) := \min\lbrace\max\lbrace P(x), \varepsilon/2\rbrace, 1 - \varepsilon/2\rbrace \in [\varepsilon/2, 1 - \varepsilon/2]$ makes $G^{-1} \circ P _ {\varepsilon} \in C(𝒳)$, so choosing $\beta _ {K}$ with $\Vert x _ {K}^{\prime}\beta _ {K} - G^{-1} \circ P _ {\varepsilon}\Vert _ {\infty} \lt \varepsilon/(2\Vert g\Vert _ {\infty})$ yields $\Vert P - G(x _ {K}^{\prime}\beta _ {K})\Vert _ {\infty} \le \Vert P - P _ {\varepsilon}\Vert _ {\infty} + \Vert g\Vert _ {\infty}\Vert x _ {K}^{\prime}\beta _ {K} - G^{-1} \circ P _ {\varepsilon}\Vert _ {\infty} \lt \varepsilon$ while keeping $0 \lt G(x _ {K}(x)^{\prime}\beta _ {K}) \lt 1$ everywhere.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 92-92; manuscript p. 813.

---

### Definition (25.4 latent variable binary choice model)

**Depends on:** Definition (25.2 response probability), Definition (25.3 binary choice index model)

**Statement.**
An index model can be interpreted as a latent variable model. Consider

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    e & \sim G(e) \cr
    Y & =\mathbb{1}\left\lbrace Y^{\ast}\gt0\right\rbrace=\left\lbrace\begin{array}{cc}
    1 & \text { if } Y^{\ast}\gt0 \cr
    0 & \text { otherwise. }
    \end{array}\right.
    \end{aligned}
$$

In this model the observables are $(Y, X)$. The variable $Y^{\ast}$ is latent, linear in $X$ and an error $e$, with the latter drawn from a symmetric distribution $G$. The observed binary variable $Y$ equals 1 if the latent variable $Y^{\ast}$ exceeds zero and equals 0 otherwise.

**Note (addendum).** Mathematical completion: Writing $e \sim G(e)$ for the marginal distribution of $e$ omits an essential structural premise: to induce the index response probability $P(x) = G(x^{\prime}\beta)$ in `Result (25.4 equivalence of latent variable and index models)`, the latent error $e$ must satisfy conditional distribution invariance $ℙ[e \le u \mid X = x] = G(u)$ for $ℙ _ {X}$-a.e. $x \in ℝ^{k}$ and all $u \in ℝ$ (equivalently, full independence $e \perp X$ with marginal CDF $G$), rather than merely marginal $e \sim G$ or mean independence $𝔼[e \mid X] = 0$. Furthermore, under symmetry $G(-u) = 1 - G(u)$ for all $u \in ℝ$, $G$ has no point masses, so $ℙ[Y^{\ast} = 0 \mid X] = ℙ[e = -X^{\prime}\beta \mid X] = 0$ a.s. and the strict threshold $Y = \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ agrees $ℙ$-a.s. with $Y = \mathbb{1}\lbrace Y^{\ast} \ge 0\rbrace$.

**Note.** Section 25.4 Latent Variable Interpretation. Source passage: Ch_25/Ch_25.md, lines 107-120; manuscript p. 814.

---

### Result (25.4 equivalence of latent variable and index models)

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.4 latent variable binary choice model)

**Regime.** latent variable model Y* = X'beta + e with Y = 1{Y* > 0}; error e independent of X with distribution function G symmetric about zero

**Delivers.** response probability identity P(x) = G(x'beta) equating the latent threshold choice model with a single-index model

**Statement.**
This shows that the response probability is $P(x)=G\left(x^{\prime} \beta\right)$ which is an index model with link function $G(u)$.

This latent variable model corresponds to a choice model where $Y^{\ast}$ is an individual's relative utility (or profit) of the options $Y=1$ and $Y=0$, and the individual selects the option with the higher utility. We see that this structural choice model is identical to an index model with link function equalling the distribution of the error. It is a probit model if the error $e$ is standard normal and is a logit model if $e$ is logistically distributed.

**Proof.**
The event $Y=1$ is the same as $Y^{\ast}\gt0$, which is the same as

$$
    X^{\prime} \beta+e\gt0 . \qquad (25.3)
$$

This means that the response probability is

$$
    P(x)=ℙ\left[e\gt-x^{\prime} \beta\right]=1-G\left(-x^{\prime} \beta\right)=G\left(x^{\prime} \beta\right) .
$$

The final equality uses the assumption that $G(u)$ is symmetric about zero.

**Note (addendum).** Mathematical completion: Three hypotheses are used in the chain $P(x) = ℙ[Y = 1 \mid X = x] = ℙ[X^{\prime}\beta + e \gt 0 \mid X = x] = ℙ[e \gt -x^{\prime}\beta] = 1 - G(-x^{\prime}\beta) = G(x^{\prime}\beta)$: (1) *Conditional independence* $e \perp X$ (or $ℙ[e \le u \mid X = x] = G(u)$ $ℙ _ {X}$-a.e.): dropping $e \perp X$ falsifies the third equality—if $X \sim \mathrm{N}(0, 1)$, $\beta = 0$, and $e = X \sim \Phi$, then $e \sim \Phi$ marginally yet $P(x) = \mathbb{1}\lbrace x \gt 0\rbrace \ne 1/2 = \Phi(0)$. (2) *Symmetry and continuity* ${1} - G(-u) = G(u)$: for any CDF $G$, $ℙ[e \gt -u] = 1 - G(-u)$ always holds, whereas ${1} - G(-u) = G(u)$ requires both $e \stackrel{d}{=} -e$ and $ℙ[e = u] = 0$; when $G$ is asymmetric, $P(x) = 1 - G(-x^{\prime}\beta) \ne G(x^{\prime}\beta)$—for example, a Gumbel error $G(u) = \exp(-e^{-u})$ yields the complementary log-log link $P(x) = 1 - \exp(-e^{x^{\prime}\beta}) \ne \exp(-e^{-x^{\prime}\beta})$ for all $x^{\prime}\beta \ne 0$. (3) *Converse realization*: conversely, any single-index model $P(x) = G(x^{\prime}\beta)$ with continuous symmetric CDF $G$ is generated by $Y = \mathbb{1}\lbrace X^{\prime}\beta + e \gt 0\rbrace$ upon taking $U \sim \mathrm{Uniform}(0, 1)$ independent of $X$ and $e := G^{-1}(U) \sim G$ (`hansen_2022_probabilitystatistics :: Definition (2.9 quantiles and percentiles)`), since $1 - U \sim \mathrm{Uniform}(0, 1)$ gives $ℙ[x^{\prime}\beta + e \gt 0 \mid X = x] = 1 - G(-x^{\prime}\beta) = G(x^{\prime}\beta)$.

**Note.** The derivation of $P(x) = G(x'\beta)$ from the threshold event $Y^\ast \gt 0$ and symmetry of $G$ immediately precedes the statement. Section 25.4 Latent Variable Interpretation. Source passage: Ch_25/Ch_25.md, lines 135-137; proof lines 122-134; manuscript p. 814-815.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L802-L820)

---

### Result (25.4 scale non-identification and identified parameters)

**Depends on:** Definition (25.2 marginal effect), Definition (25.3 binary choice index model), Definition (25.4 latent variable binary choice model), Result (25.4 equivalence of latent variable and index models)

**Regime.** latent variable model Y* = X'beta + e with Y = 1{Y* > 0} and e = sigma * varepsilon where varepsilon ~ G(u) has unit variance

**Delivers.** separate non-identification of (beta, sigma) and point identification of scaled coefficients beta* = beta/sigma, coefficient ratios, and marginal effects

**Statement.**
You may have noticed that we have discussed cases where the error $e$ is either standard normal or standard logistic, that is, their scale is fixed. This is because the scale of the error distribution is not identified.

While the coefficient $\beta$ is not identified the following parameters are identified:

1. Scaled coefficients: $\beta^{\ast}=\beta / \sigma$.
2. Ratios of coefficients: $\beta _ {1} / \beta _ {2}=\beta _ {1}^{\ast} / \beta _ {2}^{\ast}$.
3. Marginal effects: $\frac{\partial}{\partial x} P(x)=\frac{\beta}{\sigma} g\left(\frac{x^{\prime} \beta}{\sigma}\right)=\beta^{\ast} g\left(x^{\prime} \beta^{\ast}\right)$.

These only depend on $\beta^{\ast}$ so are identified.

**Proof.**
To see this, suppose that $e=\sigma \varepsilon$ where $\varepsilon$ has a distribution $G(u)$ with unit variance. Then the response probability is

$$
    ℙ[Y=1 \mid X=x]=ℙ\left[\sigma e\gt-x^{\prime} \beta\right]=G\left(\frac{x^{\prime} \beta}{\sigma}\right)=G\left(x^{\prime} \beta^{\ast}\right)
$$

where $\beta^{\ast}=\beta / \sigma$. This is an index model with coefficient $\beta^{\ast}$. This means that $\beta$ and $\sigma$ are not separately identified; only the ratio $\beta^{\ast}=\beta / \sigma$ is identified. The standard solution is to normalize $\sigma$ to a convenient value. The probit and logit models use the normalizations $\sigma=1$ and $\sigma=\pi / \sqrt{3} \simeq 1.8$, respectively.

Two consequences of the above analysis are that (1) interpretation of the coefficient vector $\beta$ cannot be separated from the scale of the error; and (2) the coefficients of probit and logit models cannot be compared without rescaling. In general, it is best to interpret the coefficient of a probit model as $\beta / \sigma$, the structural coefficient scaled by the stuctural standard deviation, and to interpret the coefficient of a logit model as $\beta / v$, the structural coefficient scaled by the structural logistic scale parameter $v=\sigma \sqrt{3} / \pi$. For a rough comparison ${ }^{2}$ of probit and logit coefficients multiply the probit coefficients by 1.8 or divide the logit coefficients by 1.8.

**Note (printed slip).** In the response probability display of the derivation, the middle expression prints $ℙ[\sigma e \gt -x'\beta]$; read $ℙ[\sigma \varepsilon \gt -x'\beta]$ since $e = \sigma \varepsilon$.

**Note (addendum).** Mathematical completion: Separate non-identification of $(\beta, \sigma)$ holds for ${\sigma \gt 0}$ ($\varepsilon \perp X$ with continuous symmetric CDF $G$): for every $c \gt 0$, replacing $(\beta, \sigma)$ by $(c\beta, c\sigma)$ leaves $\beta^{\ast} = \beta/\sigma$ and hence $P(x) = G(x^{\prime}\beta^{\ast})$ and the joint law of $(Y, X)$ unchanged (and when $X$ includes a constant intercept $X _ {1} \equiv 1$, location shifts $e \mapsto e + \mu$ are likewise absorbed into $\beta _ {1} \mapsto \beta _ {1} + \mu$, necessitating a zero-location normalization $𝔼[\varepsilon] = 0$ or $\mathop{\mathrm{med}}\nolimits[\varepsilon] = 0$; in the logit model, normalizing the standard logistic scale $v = 1$ sets $\mathop{\mathrm{var}}\nolimits[e] = \pi^{2}/3$, i.e., $\sigma = \pi/\sqrt{3} \approx 1.8138$ by `hansen_2022_probabilitystatistics :: Result (3.15 logistic moments)`). Conversely, point identification of $\beta^{\ast}$ in item 1 requires two omitted premises: (a) strict monotonicity of $G$ on $ℝ$ (so $G^{-1} : (0, 1) \to ℝ$ exists; if $G$ is flat outside $[-1, 1]$ and $\vert X^{\prime}\beta^{\ast}\vert \gt 1$ a.s., local perturbations of $\beta^{\ast}$ leave $P(X) \in \lbrace0, 1\rbrace$ unchanged) and (b) regressor non-collinearity $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \in ℝ^{k} \setminus \lbrace0\rbrace$ (e.g. $𝔼[XX^{\prime}] \gt 0$), under which $G(X^{\prime}\beta _ {1}^{\ast}) = G(X^{\prime}\beta _ {2}^{\ast})$ a.s. implies $X^{\prime}(\beta _ {1}^{\ast} - \beta _ {2}^{\ast}) = 0$ a.s. and hence $\beta _ {1}^{\ast} = \beta _ {2}^{\ast}$. In item 2, identification of $\beta _ {1}/\beta _ {2} = \beta _ {1}^{\ast}/\beta _ {2}^{\ast}$ additionally requires $\beta _ {2} \ne 0$ (equivalently $\beta _ {2}^{\ast} \ne 0$), and item 3 requires differentiability $g = G^{\prime}$ and functionally independent continuous coordinates of $x$.

**Note.** The scale-invariance argument sits between the opening non-identification claim and the numbered list of identified parameters. Footnote 2 notes that rescaling probit or logit coefficients by 1.8 gives only a rough comparison because the normalization aligns the error scale while the two models remain different. Section 25.4 Latent Variable Interpretation. Source passage: Ch_25/Ch_25.md, lines 139-139, 150-156; proof lines 140-148; manuscript p. 815.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L822-L850)

---

### Result (25.4 nonparametric non-identification of link and index)

**Depends on:** Definition (25.2 response probability), Definition (25.4 latent variable binary choice model)

**Regime.** nonparametric latent variable binary choice model Y* = m(X) + e, Y = 1{Y* > 0}, with e ~ G independent of X

**Delivers.** separate non-identification of nonparametric (G, m) and identification only of the composite response probability P(x) = 1 - G(-m(x))

**Statement.**
Concerning identification, if we take a broader nonparametric view the error distribution $G(u)$ is not identified.

The joint distribution identifies $P(x)$. If $G(e)$ and $m(x)$ are nonparametric they cannot be separately identified from the response probability. Only the composite (25.4) is identified.

An important implication is that there is no loss of generality in setting $G(u)$ equal to a specific parametric distribution such as the normal so long as the function $m(x)$ is treated nonparametrically.

**Proof.**
To see this, write the structural equation nonparametrically as $Y^{\ast}=m(X)+e$. The response probability is

$$
    P(x)=1-G(-m(x)) . \qquad (25.4)
$$

**Note (addendum).** Mathematical completion: Assuming $e \perp X$ has CDF $G$, separate non-identification of $(G, m)$ is proved by explicit observational equivalence: for any strictly increasing continuous bijection $T : ℝ \to ℝ$ (choosing odd $T(-u) = -T(u)$ such as $T(u) = u^{3}$ or $T(u) = \sinh(u)$ preserves zero-symmetry), define $\widetilde{m}(x) := -T(-m(x))$ and $\widetilde{e} := T(e)$ with CDF $\widetilde{G}(t) := ℙ[T(e) \le t] = G(T^{-1}(t))$; then $1 - \widetilde{G}(-\widetilde{m}(x)) = 1 - G(T^{-1}(T(-m(x)))) = 1 - G(-m(x)) = P(x)$ for every $x \in ℝ^{k}$, so, whenever $T(u _ {0}) \ne u _ {0}$ at some $u _ {0}$ with $G(v) \ne G(u _ {0})$ for all $v \ne u _ {0}$ (then $\widetilde{G}(T(u _ {0})) = G(u _ {0}) \ne G(T(u _ {0}))$, so $\widetilde{G} \ne G$; by contrast $T = \mathrm{id}$, or $e \sim \mathrm{Uniform}(-1, 1)$, $\vert m\vert \le 1$ and $T$ equal to the identity on $[-1, 1]$, returns the same pair), $(\widetilde{G}, \widetilde{m}) \ne (G, m)$ induces the identical joint distribution of $(Y, X)$ (`Definition (25.2 response probability)`). Note a boundary qualification on the concluding remark: setting $G = \Phi$ with a finite-valued function $\widetilde{m}(x) := \Phi^{-1}(P(x))$ incurs no loss of generality if and only if $0 \lt P(x) \lt 1$ on the support of $X$ (since $\Phi(ℝ) = (0, 1)$, whereas if $P(x) \in \lbrace0, 1\rbrace$ on a set of positive $ℙ _ {X}$-measure—for instance when $e \sim \mathrm{Uniform}(-1, 1)$ and $\vert m(X)\vert \gt 1$ with positive probability—then $\Phi^{-1}(P(x)) \in \lbrace-\infty, +\infty\rbrace$ cannot be represented by a finite real-valued $\widetilde{m}$).

**Note.** The derivation of the composite response probability formula (25.4) sits between the opening claim and the concluding identification summary. Section 25.4 Latent Variable Interpretation. Source passage: Ch_25/Ch_25.md, lines 158-158, 165-167; proof lines 159-163; manuscript p. 815.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L854-L885)

---

### Definition (25.5 binary choice log-likelihood and MLE)

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 probit model), Definition (25.3 logit model)

**Statement.**
In the index model $ℙ[Y=1 \mid X]=G\left(X^{\prime} \beta\right), Y$ is conditionally Bernoulli, so its conditional probability mass function is

$$
    \pi(Y \mid X)=G\left(X^{\prime} \beta\right)^{Y}\left(1-G\left(X^{\prime} \beta\right)\right)^{1-Y}=G\left(X^{\prime} \beta\right)^{Y} G\left(-X^{\prime} \beta\right)^{1-Y}=G\left(Z^{\prime} \beta\right) \qquad (25.5)
$$

where

$$
    Z=\left\lbrace\begin{array}{cc}
    X & \text { if } Y=1 \cr
    -X & \text { if } Y=0 .
    \end{array}\right.
$$

Taking logs and summing across observations we obtain the log-likelihood function:

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \log G\left(Z _ {i}^{\prime} \beta\right) .
$$

For the probit and logit models this is

$$
    \begin{aligned}
    \ell _ {n}^{\text {probit }}(\beta) & =\sum _ {i=1}^{n} \log \Phi\left(Z _ {i}^{\prime} \beta\right) \cr
    \ell _ {n}^{\mathop{\mathrm{logit}}\nolimits}(\beta) & =\sum _ {i=1}^{n} \log \Lambda\left(Z _ {i}^{\prime} \beta\right) .
    \end{aligned}
$$

The MLE is the value which maximizes $\ell _ {n}(\beta)$. We write this as

$$
    \begin{aligned}
    \widehat{\beta}^{\text {probit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}^{\text {probit }}(\beta) \cr
    \widehat{\beta}^{\text {logit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}^{\text {logit }}(\beta) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Writing $Z = (2Y - 1)X$, for $Y \in \lbrace0, 1\rbrace$ and ${1} - G(u) = G(-u)$ one checks (25.5) case-by-case: at $Y = 1$, $G(X^{\prime}\beta)^{1}(1 - G(X^{\prime}\beta))^{0} = G(X^{\prime}\beta) = G(Z^{\prime}\beta)$, and at $Y = 0$, $G(X^{\prime}\beta)^{0}G(-X^{\prime}\beta)^{1} = G(-X^{\prime}\beta) = G(Z^{\prime}\beta)$. Forming $\ell _ {n}(\beta) = \sum _ {i=1}^{n}\log G(Z _ {i}^{\prime}\beta) \in (-\infty, 0)$ as the conditional log-likelihood given $(X _ {1}, \dots, X _ {n})$ requires conditional independence of $(Y _ {1}, \dots, Y _ {n})$ given $(X _ {1}, \dots, X _ {n})$ and strict positivity $0 \lt G(u) \lt 1$ on $ℝ$ (satisfied by $\Phi$ and $\Lambda$). Crucially, on the unrestricted space $\beta \in ℝ^{k}$, $\mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℝ^{k}}\ell _ {n}(\beta)$ can be empty even when $𝑿 = [X _ {1}, \dots, X _ {n}]^{\prime}$ has full column rank $k$: by Albert and Anderson (1984, Theorem 1) and Correia, Guimarães, and Zylkin (2026, Proposition 1), a finite maximizer $\widehat{\beta} \in ℝ^{k}$ fails to exist if and only if the sample exhibits complete or quasi-complete separation, i.e., there exists $\gamma^{\ast} \in ℝ^{k} \setminus \lbrace0\rbrace$ such that $Z _ {i}^{\prime}\gamma^{\ast} \ge 0$ for all $i = 1, \dots, n$ (along $\beta + t\gamma^{\ast}$ as $t \to +\infty$, $\ell _ {n}(\beta + t\gamma^{\ast})$ increases strictly toward a boundary supremum at infinity); on a compact parameter set $B \subset ℝ^{k}$ (`Theorem 25.1`–`Theorem 25.2`), continuity of $\ell _ {n}$ guarantees a measurable maximizer on $B$ for every sample by Jennrich (1969, Lemma 2).

**Note.** Verification of the conditional probability mass function identity (25.5) is posed in Exercise 25.4 (marked UNVERIFIED). Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 178-206, 246-253; manuscript p. 816-817.

**Note (references).** (1) Albert, A. and J. A. Anderson (1984): “On the existence of maximum likelihood estimates in logistic regression models,” *Biometrika*, 71, 1-10. · [DOI 10.1093/biomet/71.1.1](https://doi.org/10.1093/biomet/71.1.1) (2) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989) (3) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)

---

### Definition (25.5 log-link derivatives and inverse Mills ratio)

**Depends on:** Definition (25.3 binary choice index model), Definition (25.3 probit model), Definition (25.3 logit model)

**Statement.**
Define the first and (negative) second derivatives of the log distribution function: $h(x)=\frac{d}{d x} \log G(x)$ and $H(x)=-\frac{d^{2}}{d x^{2}} \log G(x)$. For the logit model these equal (See Exercise 25.5)

$$
    \begin{aligned}
    h _ {\text {logit }}(x) & =1-\Lambda(x) \cr
    H _ {\text {logit }}(x) & =\Lambda(x)(1-\Lambda(x))
    \end{aligned}
$$

and for the probit model (See Exercise 25.6)

$$
    \begin{aligned}
    & h _ {\text {probit }}(x)=\frac{\phi(x)}{\Phi(x)} \stackrel{\text { def }}{=} \lambda(x) \cr
    & H _ {\text {probit }}(x)=\lambda(x)(x+\lambda(x)) .
    \end{aligned}
$$

The function $\lambda(x)=\phi(x) / \Phi(x)$ is known as the **inverse Mills ratio**.

**Note (addendum).** Mathematical completion: To make `Theorem 25.3` and `Theorem 25.4` self-contained without relying on unverified `Exercise 25.5` or `Exercise 25.6`, let $G \in C^{2}(ℝ)$ satisfy $G \gt 0$ and $g = G^{\prime}$, so $h(x) = g(x)/G(x)$ and $H(x) = -h^{\prime}(x) = (g(x)^{2} - G(x)g^{\prime}(x))/G(x)^{2}$. For logit, $\Lambda(x) = (1 + e^{-x})^{-1}$ gives $\Lambda^{\prime}(x) = e^{-x}(1 + e^{-x})^{-2} = \Lambda(x)(1 - \Lambda(x))$, whence $h _ {\mathrm{logit}}(x) = \Lambda^{\prime}(x)/\Lambda(x) = 1 - \Lambda(x)$ and $H _ {\mathrm{logit}}(x) = -h _ {\mathrm{logit}}^{\prime}(x) = \Lambda^{\prime}(x) = \Lambda(x)(1 - \Lambda(x)) = \frac{1}{4} - (\Lambda(x) - \frac{1}{2})^{2} \in (0, 1/4] \subset (0, 1]$ with evenness $H _ {\mathrm{logit}}(-x) = H _ {\mathrm{logit}}(x)$. For probit, $\Phi^{\prime}(x) = \phi(x) \gt 0$ and $\phi^{\prime}(x) = -x\phi(x)$ give $h _ {\mathrm{probit}}(x) = \phi(x)/\Phi(x) = \lambda(x) \gt 0$ and, by the quotient rule, $\lambda^{\prime}(x) = (-x\phi(x)\Phi(x) - \phi(x)^{2})/\Phi(x)^{2} = -\lambda(x)(x + \lambda(x))$, whence $H _ {\mathrm{probit}}(x) = -\lambda^{\prime}(x) = \lambda(x)(x + \lambda(x)) \in (0, 1)$ (`hansen_2022_probabilitystatistics :: Theorem 5.7`, asymmetric since $\lim _ {x \to +\infty}H _ {\mathrm{probit}}(x) = 0$ while $\lim _ {x \to -\infty}H _ {\mathrm{probit}}(x) = 1$).

**Note.** Verification of the closed-form expressions for the logit and probit log-link derivatives is posed in Exercise 25.5 and Exercise 25.6 (both marked UNVERIFIED). Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 208-226; manuscript p. 816.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (25.5 binary choice score and Hessian)

**Depends on:** Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio)

**Statement.**
The likelihood score and Hessian are

$$
    \begin{aligned}
    S _ {n}(\beta) & =\frac{\partial}{\partial \beta} \ell _ {n}(\beta)=\sum _ {i=1}^{n} Z _ {i} h\left(Z _ {i}^{\prime} \beta\right)  \qquad (25.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    ℋ _ {n}(\beta) & =-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta)=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} H\left(Z _ {i}^{\prime} \beta\right) . \qquad (25.7)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $G \in C^{2}(ℝ)$ with $G(u) \gt 0$ for all $u \in ℝ$, applying the chain rule to $\beta \mapsto \log G(Z _ {i}^{\prime}\beta)$ via $\frac{\partial}{\partial\beta}(Z _ {i}^{\prime}\beta) = Z _ {i}$ gives (25.6), and differentiating a second time via $\frac{\partial}{\partial\beta^{\prime}}[Z _ {i}h(Z _ {i}^{\prime}\beta)] = Z _ {i}h^{\prime}(Z _ {i}^{\prime}\beta)Z _ {i}^{\prime} = -Z _ {i}Z _ {i}^{\prime}H(Z _ {i}^{\prime}\beta)$ yields (25.7) because $Y _ {i} \in \lbrace0, 1\rbrace$ implies $(2Y _ {i} - 1)^{2} = 1$ and hence $Z _ {i}Z _ {i}^{\prime} = (2Y _ {i} - 1)^{2}X _ {i}X _ {i}^{\prime} = X _ {i}X _ {i}^{\prime}$. Note also the residual forms under $G(-u) = 1 - G(u)$ and $g(-u) = g(u)$: $Z _ {i}h(Z _ {i}^{\prime}\beta) = X _ {i}\frac{g(X _ {i}^{\prime}\beta)}{G(X _ {i}^{\prime}\beta)(1 - G(X _ {i}^{\prime}\beta))}(Y _ {i} - G(X _ {i}^{\prime}\beta))$, which in the canonical logit case $g = \Lambda(1 - \Lambda)$ simplifies to $S _ {n}^{\mathrm{logit}}(\beta) = \sum _ {i=1}^{n}X _ {i}(Y _ {i} - \Lambda(X _ {i}^{\prime}\beta))$ and $ℋ _ {n}^{\mathrm{logit}}(\beta) = \sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\Lambda(X _ {i}^{\prime}\beta)(1 - \Lambda(X _ {i}^{\prime}\beta))$ (independent of $Y _ {i}$).

**Note.** Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 230-242; manuscript p. 817.

---

### Result (25.5 global concavity of probit and logit log-likelihoods)

**Depends on:** Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian)

**Regime.** sample {(Y_i, X_i) : i = 1, ..., n} with Y_i in {0, 1}; log-concave link G (including probit and logit)

**Delivers.** positivity of H_logit(x) and H_probit(x), global concavity of the sample probit and logit log-likelihoods, and uniqueness of the MLEs

**Statement.**
Examining (25.7) we can see that $H(x)\gt0$ implies that $ℋ _ {n}(\beta)\gt0$ globally in $\beta$. This in turn implies that the log-likelihood $\ell _ {n}(\beta)$ is globally concave. Since both $H _ {\text {logit }}(x)\gt0$ and $H _ {\text {probit }}(x)\gt0$ we deduce that the probit and logit log likelihood functions $\ell _ {n}^{\text {probit }}(\beta)$ and $\ell _ {n}^{\text {logit }}(\beta)$ are globally concave in $\beta$.

Since the probit and logit log-likelihoods are globally concave $\widehat{\beta}^{\text {probit }}$ and $\widehat{\beta}^{\text {logit }}$ are unique. There is no explicit solution so they need to be found numerically. As the log likelihoods are smooth, concave, with known first and second derivatives, numerical optimization is straightforward.

**Referenced equations:**

$$
    \begin{aligned}
    ℋ _ {n}(\beta) & =-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta)=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} H\left(Z _ {i}^{\prime} \beta\right) . \qquad (25.7)
    \end{aligned}
$$

**Proof.**
Both the logit and probit have the property that $H(x)\gt0$. This is easily seen for the logit case because it is the product of the distribution function and its complement, but less so for the probit case. Here we make use of a convenient property of **log concave** ${ }^{3}$ functions: if a density $f(x)$ is log concave then the distribution function $F(x)$ is log concave. The standard normal density $\phi(x)$ is log concave ${ }^{4}$, implying that $\Phi(x)$ is log concave, implying $H _ {\text {probit }}(x)\gt0$ as desired.

**Note (printed slip).** Footnote 4 prints $\log \phi(x) = -\log(2\pi) - x^2/2$; read $\log \phi(x) = -\frac{1}{2}\log(2\pi) - x^2/2$.

**Note (addendum).** Mathematical completion: Three refinements are required for Lean 4 rigor: (1) *Strict log-concavity of* $\Phi$: In general, log-concavity of a density $f$ implies weak log-concavity of $F$ (Bagnoli and Bergstrom (2005, Theorem 1)); to prove strict positivity $H(x) \gt 0$ on $ℝ$ when $f \in C^{1}(ℝ)$ satisfies $f \gt 0$, $\lim _ {u \to -\infty}f(u) = 0$, and $(\log f)^{\prime} = f^{\prime}/f$ strictly decreasing (for $\phi$, $(\log\phi)^{\prime}(u) = -u$ has derivative $-1 \lt 0$), observe that for all $u \lt x$, $f^{\prime}(u)/f(u) \gt f^{\prime}(x)/f(x) \implies f^{\prime}(u) \gt \frac{f^{\prime}(x)}{f(x)}f(u)$, and integrating over $u \in (-\infty, x)$ gives $f(x) \gt \frac{f^{\prime}(x)}{f(x)}F(x)$, hence $H(x) = (f(x)^{2} - F(x)f^{\prime}(x))/F(x)^{2} \gt 0$ (equivalently for probit, $H _ {\mathrm{probit}}(x) = 1 - \mathop{\mathrm{var}}\nolimits[U \mid U \lt x] \in (0, 1)$ for $U \sim \mathrm{N}(0, 1)$ by `hansen_2022_probabilitystatistics :: Theorem 5.8`). (2) *Missing rank condition for* $ℋ _ {n}(\beta) \gt 0$: For $c \in ℝ^{k}$, $c^{\prime}ℋ _ {n}(\beta)c = \sum _ {i=1}^{n}(X _ {i}^{\prime}c)^{2}H(Z _ {i}^{\prime}\beta)$, so $H \gt 0$ alone implies only positive semidefiniteness $ℋ _ {n}(\beta) \ge 0$ (global weak concavity of $\ell _ {n}$); strict positive definiteness $ℋ _ {n}(\beta) \gt 0$ (and strict concavity of $\ell _ {n}$ via $\frac{d^{2}}{dt^{2}}\ell _ {n}((1-t)\beta _ {1} + t\beta _ {2}) \lt 0$) holds if and only if $𝑿 = [X _ {1}, \dots, X _ {n}]^{\prime}$ has full column rank $k$ ($\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$; if $X _ {i1} = X _ {i2}$, $\ell _ {n}$ is flat along $(1, -1, 0, \dots, 0)^{\prime}$ and maximizers are non-unique). (3) *Uniqueness vs finite existence*: Strict concavity implies at most one maximizer in $ℝ^{k}$, not existence; under $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, a unique finite MLE $\widehat{\beta} \in ℝ^{k}$ exists if and only if there is no $\gamma^{\ast} \in ℝ^{k} \setminus \lbrace0\rbrace$ with $Z _ {i}^{\prime}\gamma^{\ast} \ge 0$ for all $i = 1, \dots, n$ (Correia, Guimarães, and Zylkin (2026, Proposition 1): if no such $\gamma^{\ast}$ exists, then for every unit vector $\gamma$ some $Z _ {i _ {0}}^{\prime}\gamma \lt 0$, so $\sup _ {\Vert\gamma\Vert=1}\ell _ {n}(t\gamma) \le \max _ {\Vert\gamma\Vert=1}\min _ {i}\log G(tZ _ {i}^{\prime}\gamma) \to -\infty$ as $t \to +\infty$, making $-\ell _ {n}$ coercive).

**Note.** The log-concavity argument establishing $H _ {\text{logit}}(x) \gt 0$ and $H _ {\text{probit}}(x) \gt 0$ precedes the score and Hessian displays in Section 25.5. Footnote 3 defines a function $f(x)$ to be log concave if $\log f(x)$ is concave. Verification of (25.6)-(25.7) and global concavity is posed in Exercise 25.7 (marked UNVERIFIED). Section 25.5 Likelihood. Source passage: Ch_25/Ch_25.md, lines 244-244, 255-255; proof lines 228-228; manuscript p. 816-817.

**Note (references).** (1) Bagnoli, Mark and Ted Bergstrom (2005): “Log-concave probability and its applications,” *Economic Theory*, 26, 445-469. · [DOI 10.1007/s00199-004-0514-4](https://doi.org/10.1007/s00199-004-0514-4) (2) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L252-L314). Also: [`result_25_5_global_concavity_probit_logit_derivatives`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L318-L328)

---

### Definition (25.6 expected log-likelihood and pseudo-true value)

**Depends on:** Definition (25.2 response probability), Definition (25.3 binary choice index model), Definition (25.3 probit model), Definition (25.3 logit model), Definition (25.5 binary choice log-likelihood and MLE)

**Statement.**
The expected log mass function is

$$
    \ell(\beta)=𝔼\left[\log G\left(Z^{\prime} \beta\right)\right] .
$$

The model is **correctly specified** if there is a coefficient $\beta _ {0}$ such that $ℙ[Y=1 \mid X]=G\left(X^{\prime} \beta _ {0}\right)$. When this holds then $\beta _ {0}$ has the property that it maximizes $\ell(\beta)$ and thus satisfies

$$
    \beta _ {0}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\beta) . \qquad (25.8)
$$

We say that the model is **misspecified** if there is no $\beta$ such that $ℙ[Y=1 \mid X]=G\left(X^{\prime} \beta\right)$. In this case we view the model $G\left(X^{\prime} \beta\right)$ as an approximation to the response probability and define the pseudo-true coefficient $\beta _ {0}$ as the value which satisfies (25.8). By construction, (25.8) equals the true coefficient when the model is correctly specified and otherwise produces the best-fitting model with respect to the expected log mass function.

For specificity, for the probit and logit models define the population criterions

$$
    \begin{aligned}
    \ell^{\text {probit }}(\beta) & =𝔼\left[\log \Phi\left(Z^{\prime} \beta\right)\right] \cr
    \ell^{\mathop{\mathrm{logit}}\nolimits}(\beta) & =𝔼\left[\log \Lambda\left(Z^{\prime} \beta\right)\right]
    \end{aligned}
$$

and the pseudo-true values

$$
    \begin{aligned}
    \beta^{\text {probit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell^{\text {probit }}(\beta) \cr
    \beta^{\text {logit }} & =\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell^{\text {logit }}(\beta) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $\log G(Z^{\prime}\beta) \lt 0$ everywhere for $0 \lt G \lt 1$, $\ell(\beta) = 𝔼[\log G(Z^{\prime}\beta)] \in [-\infty, 0)$ is always well-defined in extended reals, and is finite for all $\beta \in ℝ^{k}$ when $𝔼\Vert X\Vert \lt \infty$ in the logit model (`Theorem 25.1`) and when $𝔼\Vert X\Vert^{2} \lt \infty$ in the probit model (`Theorem 25.2`). Conditioning on $X$ with $P(X) = ℙ[Y = 1 \mid X]$ and $G(-u) = 1 - G(u)$ yields $\ell(\beta) = 𝔼[P(X)\log G(X^{\prime}\beta) + (1 - P(X))\log(1 - G(X^{\prime}\beta))] = 𝔼[P(X)\log P(X) + (1 - P(X))\log(1 - P(X))] - 𝔼[D _ {\mathrm{KL}}(P(X) \Vert G(X^{\prime}\beta))]$, where the binary Kullback–Leibler divergence $D _ {\mathrm{KL}}(p \Vert q) := p\log(p/q) + (1 - p)\log((1 - p)/(1 - q))$ ($0\log 0 := 0$) satisfies $D _ {\mathrm{KL}}(p \Vert q) \ge 0$ with equality iff $q = p$ (since $\log u \le u - 1$ with equality iff $u = 1$). Thus under correct specification $P(X) = G(X^{\prime}\beta _ {0})$ a.s., $\ell(\beta) \le \ell(\beta _ {0})$ for all $\beta \in ℝ^{k}$ (`hansen_2022_probabilitystatistics :: Theorem 10.2`), while under misspecification $\beta _ {0}$ minimizes expected conditional KL divergence; in either regime, existence of a finite unconstrained maximizer $\beta _ {0} \in ℝ^{k}$ requires absence of population separation ($\nexists \gamma \in ℝ^{k} \setminus \lbrace0\rbrace$ with $ℙ[Z^{\prime}\gamma \ge 0] = 1$, assuming $ℙ[X^{\prime}\gamma \ne 0] \gt 0$).

**Note.** Section 25.6 Pseudo-True Values. Source passage: Ch_25/Ch_25.md, lines 267-279, 297-313; manuscript p. 817-818.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

[Next part](part_02.md)
