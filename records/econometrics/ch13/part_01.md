[Econometrics: records](../README.md) / [`ch13`](../ch13.md) / part 1 of 6

### Definition (13.2 moment equation model)

**Depends on:** none

**Statement.**
All of the models that have been introduced so far can be written as **moment equation models** where the population parameters solve a system of moment equations. Moment equation models are broader than the models so far considered and understanding their common structure opens up straightforward techniques to handle new econometric models.

Moment equation models take the following form. Let $g _ {i}(\beta)$ be a known ${\ell \times 1}$ function of the $i^{t h}$ observation and a $k \times 1$ parameter $\beta$. A moment equation model is summarized by the moment equations

$$
    𝔼\left[g _ {i}(\beta)\right]=0 \qquad (13.1)
$$

and a parameter space $\beta \in B$. For example, in the instrumental variables model $g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ with observation vector $W _ {i} \in 𝒲 \subseteq ℝ^{d}$ and parameter space $B \subseteq ℝ^{k}$, writing $g _ {i}(\beta) = g(W _ {i}, \beta) \in ℝ^{\ell}$ requires $(w \mapsto g(w, \beta))$ to be Borel measurable and Bochner/coordinatewise integrable ($𝔼\Vert g(W _ {i}, \beta)\Vert \lt \infty$) for every $\beta \in B$ on which the population moment map $m(\beta) := 𝔼[g _ {i}(\beta)] : B \to ℝ^{\ell}$ is evaluated (at minimum at the true parameter $\beta _ {0} \in B$). Writing (13.1) without an observation subscript $i$ on $m(\beta)$ implicitly assumes common marginal moment functions $𝔼[g(W _ {i}, \beta _ {0})] = 0$ for all $i = 1, \dots, n$ (as under identically distributed observations); for heterogeneous or clustered observations (`Definition (13.13 cluster-robust GMM estimator and covariance matrix)`), the population condition weakens to $n^{-1}\sum _ {i=1}^{n}𝔼[g _ {i}(\beta _ {0})] = 0$.

**Note.** Section 13.2 Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 13-21; manuscript p. 414.

---

### Definition (13.2 identification of moment equations)

**Depends on:** Definition (13.2 moment equation model)

**Statement.**
In general, we say that a parameter $\beta$ is **identified** if there is a unique mapping from the data distribution to $\beta$. In the context of the model (13.1) this means that there is a unique $\beta$ satisfying (13.1). Since (13.1) is a system of $\ell$ equations with $k$ unknowns, then it is necessary that $\ell \geq k$ for there to be a unique solution. If $\ell=k$ we say that the model is **just identified**, meaning that there is just enough information to identify the parameters. If $\ell\gt k$ we say that the model is **overidentified**, meaning that there is excess information. If $\ell\lt k$ we say that the model is **underidentified**, meaning that there is insufficient information to identify the parameters. In general, we assume that $\ell \geq k$ so the model is either just identified or overidentified.

**Referenced equations:**

$$
    𝔼\left[g _ {i}(\beta)\right]=0 \qquad (13.1)
$$

**Note (addendum).** Mathematical completion: Three distinct identification notions govern Lean 4 formalization of (13.1): (1) *Global moment identification on* $B$ means there exists a unique $\beta _ {0} \in B$ satisfying $m(\beta) := 𝔼[g _ {i}(\beta)] = 0$, i.e., $m(\beta _ {0}) = 0$ and $m(\beta) \ne 0$ for all $\beta \in B \setminus \lbrace\beta _ {0}\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 11.1`; Antoine and Renault (2012, Assumption 1)). (2) *Role of the order condition* $\ell \ge k$ *and local rank identification*: Strictly speaking, $\ell \ge k$ is not set-theoretically necessary for a nonlinear map $m : ℝ^{k} \to ℝ^{\ell}$ to have a unique zero (for $\ell = 1 \lt 2 = k$, $m(\beta _ {1}, \beta _ {2}) = \beta _ {1}^{2} + \beta _ {2}^{2} = 0$ on $ℝ^{2}$ has unique solution $(0, 0)^{\prime}$, though $\nabla m(0, 0) = 0$ destroys $\sqrt{n}$-regularity); rather, $\ell \ge k$ is necessary for *linear* systems $m(\beta) = \mu - 𝑸\beta = 0$ (since $\dim\ker(𝑸) \ge k - \ell \ge 1$ when $\ell \lt k$) and for *first-order local identification* $\mathop{\mathrm{rank}}\nolimits(𝑸(\beta _ {0})) = k$ where $𝑸(\beta) := \frac{\partial}{\partial\beta^{\prime}}m(\beta) \in ℝ^{\ell \times k}$ on an open neighborhood of $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$ (by the Inverse Function Theorem, $\mathop{\mathrm{rank}}\nolimits(𝑸(\beta _ {0})) = k$ forces $\ell \ge k$ and ensures local injectivity near $\beta _ {0}$; Rothenberg (1971, Theorem 1); Antoine and Renault (2012, Assumption 3)). Conversely, $\ell \ge k$ is never sufficient without full rank or nonlinearity checks ($m(\beta) = (\beta^{2} - 1, \beta^{4} - 1)^{\prime}$ on $B = ℝ$ has $\ell = 2 \gt 1 = k$ yet two zeros ${\pm 1}$). (3) *GMM criterion identification*: Minimizing $Q _ {0}(\beta) := m(\beta)^{\prime}𝑾m(\beta)$ uniquely identifies $\beta _ {0}$ on $B$ if and only if $𝑾m(\beta) \ne 0$ for all $\beta \in B \setminus \lbrace\beta _ {0}\rbrace$ (Newey and McFadden (1994, Lemma 2.3)): when $𝑾 \gt 0$ is strictly positive definite this is equivalent to $m(\beta) = 0 \iff \beta = \beta _ {0}$, whereas if $𝑾 \ge 0$ is merely positive semidefinite with $\ker(𝑾) \ne \lbrace0\rbrace$, any $\beta \ne \beta _ {0}$ with $m(\beta) \in \ker(𝑾) \setminus \lbrace0\rbrace$ creates a spurious global zero $Q _ {0}(\beta) = 0$.

**Note.** Section 13.2 Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 23-23; manuscript p. 414.

**Note (references).** (1) Antoine, B. and Renault, E. (2012), "Efficient minimum distance estimation with multiple rates of convergence", Journal of Econometrics 170(2), 350-367. · [DOI 10.1016/j.jeconom.2012.05.010](https://doi.org/10.1016/j.jeconom.2012.05.010) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) Rothenberg, Thomas J. (1971): “Identification in parametric models,” *Econometrica*, 39, 577-591. · [DOI 10.2307/1913267](https://doi.org/10.2307/1913267)

---

### Definition (13.3 method of moments estimator)

**Depends on:** Definition (13.2 moment equation model), Definition (13.2 identification of moment equations)

**Statement.**
In this section we consider the just-identified case $\ell=k$.

Define the sample analog of (13.5)

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) . \qquad (13.2)
$$

The **method of moments estimator (MME)** $\widehat{\beta} _ {\mathrm{mm}}$ is the parameter value which sets $\bar{g} _ {n}(\beta)=0$. Thus

$$
    \bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{mm}}\right)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}\left(\widehat{\beta} _ {\mathrm{mm}}\right)=0 . \qquad (13.3)
$$

The equations (13.3) are known as the **estimating equations** as they are the equations which determine the estimator $\widehat{\beta} _ {\mathrm{mm}}$.

**Referenced equations:**

$$
    𝔼\left[g _ {i}(\beta)\right]=0 \qquad (13.1)
$$

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

**Note (printed slip).** The text introduces (13.2) as the sample analog of (13.5); read (13.1), the general population moment equation.

**Note (addendum).** Mathematical completion: Even in the just-identified case $\ell = k$, finite-sample existence, uniqueness, and Borel measurability of an exact root $\widehat{\beta} _ {\mathrm{mm}} \in B$ solving $\bar{g} _ {n}(\beta) = 0$ are not automatic (`hansen_2022_probabilitystatistics :: Definition (11.9 moment equation estimator)`): in linear IV $\bar{g} _ {n}(\beta) = n^{-1}(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta) = 0$, existence and uniqueness require $\det(𝒁^{\prime}𝑿) \ne 0$ (which can fail with positive probability for discrete regressors/instruments), while for nonlinear moments on $B \subseteq ℝ^{k}$ (such as $g _ {i}(\beta) = Y _ {i} - e^{\beta}$ on $B = ℝ$ when $\bar{Y} _ {n} \le 0$), $\bar{g} _ {n}(\beta) = 0$ may have no solution or multiple solutions. Rigorously, one defines $\widehat{\beta} _ {\mathrm{mm}}$ as a measurable approximate root satisfying $\Vert\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{mm}})\Vert \le \inf _ {\beta \in B}\Vert\bar{g} _ {n}(\beta)\Vert + o _ {p}(n^{-1/2})$; under $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$, continuous differentiability of $\bar{g} _ {n}$ near $\beta _ {0}$, $\sup _ {\beta \in 𝒩}\Vert\frac{\partial}{\partial\beta^{\prime}}\bar{g} _ {n}(\beta) - 𝑸(\beta)\Vert \xrightarrow{p} 0$ with $\det 𝑸(\beta _ {0}) \ne 0$, and $\bar{g} _ {n}(\beta _ {0}) \xrightarrow{p} 0$, the Inverse Function Theorem guarantees an exact locally unique root $\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{mm}}) = 0$ with probability approaching ${1}$.

**Note.** Section 13.3 Method of Moments Estimators. Source passage: Ch_13/Ch_13.md, lines 27-41; manuscript p. 415.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (13.4 linear IV sample moment equations)

**Depends on:** Definition (13.2 moment equation model), Definition (13.3 method of moments estimator)

**Statement.**
In the instrumental variables model $g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$. Thus (13.2) is

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)=\frac{1}{n}\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right) . \qquad (13.4)
$$

**Referenced equations:**

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) . \qquad (13.2)
$$

**Note (addendum).** Mathematical completion: With stacked data matrices $𝒁 = [Z _ {1}, \dots, Z _ {n}]^{\prime} \in ℝ^{n \times \ell}$, $𝑿 = [X _ {1}, \dots, X _ {n}]^{\prime} \in ℝ^{n \times k}$, and $𝒀 = (Y _ {1}, \dots, Y _ {n})^{\prime} \in ℝ^{n}$, we have $𝒁^{\prime}𝒀 = \sum _ {i=1}^{n}Z _ {i}Y _ {i} \in ℝ^{\ell}$ and $𝒁^{\prime}𝑿 = \sum _ {i=1}^{n}Z _ {i}X _ {i}^{\prime} \in ℝ^{\ell \times k}$, so $\beta \mapsto \bar{g} _ {n}(\beta)$ in (13.4) is an affine map $ℝ^{k} \to ℝ^{\ell}$. When $\ell \gt k$, $\dim\mathop{\mathrm{col}}\nolimits(𝒁^{\prime}𝑿) \le k \lt \ell$, so $\bar{g} _ {n}(\beta) = 0$ admits an exact solution if and only if $𝒁^{\prime}𝒀 \in \mathop{\mathrm{col}}\nolimits(𝒁^{\prime}𝑿)$, a proper linear subspace of $\ell$-dimensional Lebesgue measure zero.

**Note.** Section 13.4 Overidentified Moment Equations. Source passage: Ch_13/Ch_13.md, lines 93-97; manuscript p. 416.

---

### Definition (13.4 GMM criterion function)

**Depends on:** Definition (13.2 moment equation model), Definition (13.3 method of moments estimator)

**Statement.**
More generally we know that when errors are non-homogeneous it can be more efficient to estimate by weighted least squares. Thus for some weight matrix $𝑾$ consider the estimator

$$
    \widehat{\beta}=\left(𝑮^{\prime} 𝑾 𝑮\right)^{-1}\left(𝑮^{\prime} 𝑾 \mu\right)=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) .
$$

This minimizes the weighted sum of squares $\eta^{\prime} 𝑾 \eta$. This solution is known as the **generalized method of moments (GMM)**.

The estimator is typically defined as follows. Given a set of moment equations (13.2) and an $\ell \times \ell$ weight matrix $𝑾\gt0$ the GMM criterion function is defined as

$$
    J(\beta)=n \bar{g} _ {n}(\beta)^{\prime} 𝑾 \bar{g} _ {n}(\beta) .
$$

The factor " $n$ " is not important for the definition of the estimator but is convenient for the distribution theory. The criterion $J(\beta)$ is the weighted sum of squared moment equation errors. When $𝑾=𝑰 _ {\ell}$ then $J(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \bar{g} _ {n}(\beta)=n\left\Vert\bar{g} _ {n}(\beta)\right\Vert^{2}$, the square of the Euclidean length. Since we restrict attention to positive definite weight matrices $𝑾$ the criterion $J(\beta)$ is non-negative.

**Referenced equations:**

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) . \qquad (13.2)
$$

**Note (addendum).** Mathematical completion: Without loss of generality $𝑾 \in ℝ^{\ell \times \ell}$ is taken to be *symmetric* positive definite ($𝑾^{\prime} = 𝑾$, $𝑾 \gt 0$; any asymmetric matrix defines the identical quadratic form via its symmetric part $\frac{1}{2}(𝑾 + 𝑾^{\prime}){}$). Under $𝑾 \gt 0$, $(u, v) \mapsto u^{\prime}𝑾v$ is an inner product on $ℝ^{\ell}$ with norm $\Vert u\Vert _ {𝑾} := (u^{\prime}𝑾u)^{1/2} = \Vert 𝑾^{1/2}u\Vert$, so $J(\beta) = n\Vert\bar{g} _ {n}(\beta)\Vert _ {𝑾}^{2} \ge 0$ satisfies $J(\beta) = 0 \iff \bar{g} _ {n}(\beta) = 0$ (whereas for singular $𝑾 \ge 0$, $J(\beta) = 0 \iff \bar{g} _ {n}(\beta) \in \ker(𝑾){}$). In the motivating WLS formula $\widehat{\beta} = (𝑮^{\prime}𝑾𝑮)^{-1}(𝑮^{\prime}𝑾\mu)$ with $\mu = 𝒁^{\prime}𝒀$ and $𝑮 = 𝒁^{\prime}𝑿$, note that $\eta = \mu - 𝑮\beta = n\bar{g} _ {n}(\beta)$ gives $\eta^{\prime}𝑾\eta = nJ(\beta)$ and requires $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ so $𝑮^{\prime}𝑾𝑮 \gt 0$ is invertible (`Theorem A.4`).

**Note.** Section 13.4 Overidentified Moment Equations. Source passage: Ch_13/Ch_13.md, lines 105-119; manuscript p. 416.

---

### Definition 13.1

**Depends on:** Definition (13.4 GMM criterion function)

**Statement.**
**Definition 13.1** The **Generalized Method of Moments (GMM)** estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

**Note (addendum).** Mathematical completion: Minimizing $J(\beta)$ over a parameter space $B \subseteq ℝ^{k}$ requires explicit existence and measurable-selection hypotheses: (1) For nonlinear moments on a nonempty compact set $B \subset ℝ^{k}$, if $w \mapsto g(w, \beta)$ is Borel measurable for each $\beta \in B$, $\beta \mapsto g(w, \beta)$ is continuous on $B$ a.s., and $𝑾$ (or a random weight matrix $\widehat{𝑾}$) is symmetric positive semidefinite, then $\beta \mapsto J(\beta)$ is a Carathéodory integrand, so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B}J(\beta)$ is nonempty and compact by Weierstrass's theorem and admits a Borel-measurable selector $\widehat{\beta} _ {\mathrm{gmm}}$ by the Measurable Maximum Theorem (Jennrich (1969, Lemma 2)). (2) On non-compact $B = ℝ^{k}$, nonlinear criteria need not attain their infimum (for $g _ {i}(\beta) = e^{\beta}$ and $W = 1$, $J(\beta) = ne^{2\beta} \gt 0$ has $\inf _ {\beta \in ℝ}J(\beta) = 0$ unattained), whereas for linear IV moments on $B = ℝ^{k}$ with $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, $J(\beta)$ is strictly convex and coercive, ensuring a unique global minimizer (`Theorem 13.1`). (3) In the just-identified case $k = \ell$, equality $\widehat{\beta} _ {\mathrm{gmm}} = \widehat{\beta} _ {\mathrm{mm}}$ holds uniquely whenever $\bar{g} _ {n}(\beta) = 0$ has a unique solution $\widehat{\beta} _ {\mathrm{mm}} \in B$ and $𝑾 \gt 0$ is strictly positive definite (if $𝑾 \ge 0$ is singular, spurious minimizers can arise with $\bar{g} _ {n}(\beta) \in \ker(𝑾) \setminus \lbrace0\rbrace$).

**Note.** In the just-identified case $k = \ell$, the method of moments estimator satisfies $J(\widehat{\beta} _ {\mathrm{mm}}) = 0$ and therefore $\widehat{\beta} _ {\mathrm{gmm}} = \widehat{\beta} _ {\mathrm{mm}}$ independently of the positive definite weight matrix $𝑾$. Section 13.4 Overidentified Moment Equations. Source passage: Ch_13/Ch_13.md, lines 121-125; manuscript p. 416.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)

---

### Definition (13.5 overidentified linear IV moment model)

**Depends on:** Definition (13.2 moment equation model), Definition (13.2 identification of moment equations)

**Statement.**
In particular, we focus on the overidentified IV model with moment equations

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

where $Z _ {i}$ is ${\ell \times 1}$ and $X _ {i}$ is $k \times 1$.

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[g _ {i}(\beta)] = 𝔼[Z _ {i}(Y _ {i} - X _ {i}^{\prime}\beta)]$ for all $\beta \in ℝ^{k}$ requires $𝔼\Vert Z _ {i}Y _ {i}\Vert \lt \infty$ and $𝔼[\Vert Z _ {i}\Vert\Vert X _ {i}\Vert] \lt \infty$ (implied via Cauchy–Schwarz by $𝔼[Y _ {i}^{2}], 𝔼\Vert X _ {i}\Vert^{2}, 𝔼\Vert Z _ {i}\Vert^{2} \lt \infty$ in `Assumption 12.1`), with $\ell \ge k \ge 1$ ("overidentified" strictly referring to $\ell \gt k$, while Section 13.6 also includes just-identified $\ell = k$). Under instrument validity $𝔼[Z _ {i}e _ {i}] = 0$ at $e _ {i} = Y _ {i} - X _ {i}^{\prime}\beta _ {0}$, linearity yields $𝔼[g _ {i}(\beta)] = 𝔼[Z _ {i}X _ {i}^{\prime}] (\beta _ {0} - \beta)$, so global moment identification ($𝔼[g _ {i}(\beta)] = 0 \iff \beta = \beta _ {0}$ on $ℝ^{k}$), local Jacobian identification, and positive-definite GMM criterion identification ($𝑾 \gt 0$) are all equivalent to the single rank condition $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$ (`Definition 12.1`).

**Note.** Section 13.5 Linear Moment Models. Source passage: Ch_13/Ch_13.md, lines 137-143; manuscript p. 417.

---

### Theorem 13.1

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function), Definition (13.4 linear IV sample moment equations), Definition (13.5 overidentified linear IV moment model)

**Regime.** Deterministic sample moment minimization in the linear IV model with positive definite weight matrix W and invertible weighted cross-product matrix X'ZWZ'X. No moment condition.

**Delivers.** Closed-form linear GMM estimator in terms of the regressor matrix, instrument matrix, outcome vector, and weight matrix.

**Statement.**
**Theorem 13.1** For the overidentified IV model

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) . \qquad (13.6)
$$

**Referenced equations:**

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)=\frac{1}{n}\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right) . \qquad (13.4)
$$

**Proof.**
Given (13.5) the sample moment equations are (13.4). The GMM criterion can be written as

$$
    J(\beta)=n\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right)^{\prime} 𝑾\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right) .
$$

The GMM estimator minimizes $J(\beta)$. The first order conditions are

$$
    \begin{aligned}
    0 & =\frac{\partial}{\partial \beta} J(\widehat{\beta}) \cr
    & =2 \frac{\partial}{\partial \beta} \bar{g} _ {n}(\widehat{\beta})^{\prime} 𝑾 \bar{g} _ {n}(\widehat{\beta}) \cr
    & =-2\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) 𝑾\left(\frac{1}{n} 𝒁^{\prime}(𝒀-𝑿 \widehat{\beta})\right) .
    \end{aligned}
$$

The solution is given as follows.

**Note (printed slip).** Substituting the sample moment average (13.4) into $J(\beta) = n\bar{g} _ {n}(\beta)^{\prime}𝑾\bar{g} _ {n}(\beta)$ multiplies $(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)^{\prime}𝑾(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)$ by $n$ rather than $n^{-1}$, and the displayed first-order conditions omit the factor $n$ when differentiating $J(\beta)$; scalar rescaling leaves the minimizer (13.6) unchanged.

**Note (addendum).** Mathematical completion (second-order global optimality and exact rank conditions): Assume $𝒀 \in ℝ^{n}$, $𝑿 \in ℝ^{n \times k}$, $𝒁 \in ℝ^{n \times \ell}$ ($\ell \ge k \ge 1$), and symmetric $𝑾 \in ℝ^{\ell \times \ell}$ with $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (requiring $n \ge k$; more generally, $𝑾 \ge 0$ with $𝑴 := 𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 \gt 0$). By `Theorem A.4` (Horn and Johnson (2012, Theorem 7.2.7)), writing $𝑾 = 𝑾^{1/2}𝑾^{1/2}$ gives $𝑴 = (𝑾^{1/2}𝒁^{\prime}𝑿)^{\prime}(𝑾^{1/2}𝒁^{\prime}𝑿) \gt 0$ if and only if $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (counterexample without full rank: if $𝒁^{\prime}𝑿 = 0$, $J(\beta)$ is constant in $\beta$, every $\beta \in ℝ^{k}$ minimizes $J(\beta)$, and $𝑴^{-1}$ fails to exist). Correcting the scalar factor in the printed proof, substituting (13.4) into $J(\beta) = n\bar{g} _ {n}(\beta)^{\prime}𝑾\bar{g} _ {n}(\beta)$ gives $J(\beta) = n^{-1}(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)^{\prime}𝑾(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta)$. To prove that $\widehat{\beta} _ {\mathrm{gmm}} := 𝑴^{-1}𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝒀$ in (13.6) is the *unique global minimizer* on $ℝ^{k}$ (extending the printed first-order check, where line 2 means $2(\frac{\partial}{\partial\beta^{\prime}}\bar{g} _ {n}(\widehat{\beta}))^{\prime}𝑾\bar{g} _ {n}(\widehat{\beta})$ by `Theorem A.6` and symmetry of $𝑾$), note $𝑿^{\prime}𝒁𝑾(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\widehat{\beta} _ {\mathrm{gmm}}) = 0$; hence for every $\beta \in ℝ^{k}$, writing $𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta = (𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\widehat{\beta} _ {\mathrm{gmm}}) - 𝒁^{\prime}𝑿(\beta - \widehat{\beta} _ {\mathrm{gmm}})$ eliminates the cross term by symmetry of $𝑾$ and yields $J(\beta) = J(\widehat{\beta} _ {\mathrm{gmm}}) + n^{-1}(\beta - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}}) \gt J(\widehat{\beta} _ {\mathrm{gmm}})$ whenever $\beta \ne \widehat{\beta} _ {\mathrm{gmm}}$.

**Note.** Section 13.6 writes the linear IV GMM criterion and solves its first-order conditions immediately before the theorem. Section 13.6 GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 165-169; proof lines 147-163; manuscript p. 417.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L428-L524)

---

### Definition (13.6 one-step GMM estimator)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
While the estimator depends on $𝑾$ the dependence is only up to scale. This is because if $𝑾$ is replaced by $c 𝑾$ for some $c\gt0, \widehat{\beta} _ {\text {gmm }}$ does not change. When $𝑾$ is fixed by the user we call $\widehat{\beta} _ {\text {gmm }}$ a **one-step GMM** estimator.

**Note (addendum).** Mathematical completion: Positive scale invariance $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B}(cJ(\beta)) = \mathop{\mathrm{argmin}}\nolimits _ {\beta \in B}J(\beta)$ for $c \gt 0$ holds in both linear and nonlinear GMM because $u \mapsto cu$ is strictly increasing on $[0, \infty)$ (in the unconstrained linear formula (13.6), any nonzero scalar $c \ne 0$ cancels algebraically via $(c𝑴)^{-1}(c𝒃) = 𝑴^{-1}𝒃$, whereas $c \lt 0$ flips $J(\beta)$ from convex minimization to concave maximization). In econometrics, "one-step GMM" also encompasses predetermined data-dependent weight matrices that do not require an initial estimate of $\beta$, such as $\widehat{𝑾} = (𝒁^{\prime}𝒁)^{-1}$ for 2SLS in `Theorem 13.2`.

**Note.** In the linear IV model, the one-step GMM estimator with fixed weight matrix $𝑾$ is computed from (13.6) in Theorem 13.1. Section 13.6 GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 171-171; manuscript p. 418.

---

### Theorem 13.2

**Depends on:** Theorem 13.1, Definition (13.6 one-step GMM estimator)

**Regime.** Deterministic algebraic specialization of linear GMM with invertible instrument cross-product matrix Z'Z (for 2SLS) or invertible square cross-product matrix Z'X when k = l. No moment condition.

**Delivers.** Equality of the linear GMM estimator with 2SLS when W = (Z'Z)^{-1} and with the IV estimator when k = l.

**Statement.**
**Theorem 13.2** If $𝑾=\left(𝒁^{\prime} 𝒁\right)^{-1}$ then $\widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {2 \mathrm{sls}}$. Furthermore, if $k=\ell$ then $\widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {\mathrm{iv}}$.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) . \qquad (13.6)
$$

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \widehat{\Gamma}\right)^{-1}\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} . \qquad (12.29)
    \end{aligned}
$$

**Proof.**
The formula (13.6) applies for the over-identified $(\ell\gt k)$ and the just-identified $(\ell=k)$ case. When the model is just-identified then $𝑿^{\prime} 𝒁$ is $k \times k$ so expression (13.6) simplifies to

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝒁^{\prime} 𝑿\right)^{-1} 𝑾^{-1}\left(𝑿^{\prime} 𝒁\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right)=\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀\right)=\widehat{\beta} _ {\mathrm{iv}}
$$

the IV estimator.

The GMM estimator (13.6) resembles the 2SLS estimator (12.29). In fact they are equal when $𝑾=$ $\left(𝒁^{\prime} 𝒁\right)^{-1}$. This means that the 2SLS estimator is a one-step GMM estimator for the linear model.

**Note (addendum).** Mathematical completion: Each algebraic identity requires its own finite-sample nonsingularity hypotheses: (1) *2SLS specialization*: For $𝑾 = (𝒁^{\prime}𝒁)^{-1}$, well-posedness requires $\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$ ($n \ge \ell$, so $𝒁^{\prime}𝒁 \gt 0$ and $(𝒁^{\prime}𝒁)^{-1} \gt 0$ by `Theorem A.4`) and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ ($\ell \ge k$, so $𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿 \gt 0$ is invertible); substituting $𝑾 = (𝒁^{\prime}𝒁)^{-1}$ into (13.6) with $𝒀 = 𝒀 _ {1}$ directly yields (12.29). (2) *Just-identified IV specialization (*$k = \ell$): Requires both $\det(𝑾) \ne 0$ (satisfied for any $𝑾 \gt 0$, without requiring $𝒁^{\prime}𝒁$ to be inverted explicitly) and nonsingularity of the square $k \times k$ matrix $𝒁^{\prime}𝑿$ ($\det(𝒁^{\prime}𝑿) \ne 0$, whence $\det(𝑿^{\prime}𝒁) = \det(𝒁^{\prime}𝑿) \ne 0$). Applying reverse-order inversion $(A B C)^{-1} = C^{-1}B^{-1}A^{-1}$ (`Result (A.6 basic properties of matrix inverses)`) to square $k \times k$ factors gives $(𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿)^{-1}𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝒀 = (𝒁^{\prime}𝑿)^{-1}𝑾^{-1}(𝑿^{\prime}𝒁)^{-1}𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝒀 = (𝒁^{\prime}𝑿)^{-1}𝒁^{\prime}𝒀 = \widehat{\beta} _ {\mathrm{iv}}$ (counterexample if $𝑾$ is singular when $k = \ell = 2$: $𝑾 = \mathop{\mathrm{diag}}\nolimits(1, 0)$ makes $\mathop{\mathrm{rank}}\nolimits(𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿) \le 1 \lt 2$, so $\widehat{\beta} _ {\mathrm{gmm}}$ is undefined even when $\det(𝒁^{\prime}𝑿) \ne 0$).

**Note.** Section 13.6 derives the just-identified reduction to IV and the algebraic identity with 2SLS under $𝑾 = (𝒁^{\prime}𝒁)^{-1}$ immediately before the theorem. Section 13.6 GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 182-182; proof lines 172-180; manuscript p. 418.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L528-L561)

---

### Definition (13.7 linear GMM population matrices)

**Depends on:** Definition (13.5 overidentified linear IV moment model)

**Statement.**
Let $𝑸=𝔼\left[Z X^{\prime}\right]$ and $\Omega=𝔼\left[Z Z^{\prime} e^{2}\right]$.

**Note (addendum).** Mathematical completion: Entrywise finiteness of $𝑸 = 𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$ holds whenever $𝔼[\Vert Z\Vert\Vert X\Vert] \lt \infty$ (implied by $𝔼\Vert Z\Vert^{2} \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$ in `Assumption 12.1`), while entrywise finiteness of $\Omega = 𝔼[ZZ^{\prime}e^{2}] \in ℝ^{\ell \times \ell}$ holds whenever $𝔼[\Vert Z\Vert^{2}e^{2}] \lt \infty$ (implied under `Assumption 12.2` by Minkowski's inequality $(𝔼[e^{4}])^{1/4} \le (𝔼[Y^{4}])^{1/4} + \Vert\beta\Vert(𝔼\Vert X\Vert^{4})^{1/4} \lt \infty$ and Cauchy–Schwarz $𝔼[\Vert Z\Vert^{2}e^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$). Because $v^{\prime}\Omega v = 𝔼[(v^{\prime}Ze)^{2}] \ge 0$ for all $v \in ℝ^{\ell}$, $\Omega$ is symmetric positive semidefinite, and under $𝔼[Z e] = 0$ (`Assumption 12.1`) it equals the score covariance $\mathop{\mathrm{var}}\nolimits[Ze]$.

**Note.** Section 13.7 Distribution of GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 186-186; manuscript p. 418.

---

### Theorem 13.3

**Depends on:** Theorem 13.1, Definition (13.7 linear GMM population matrices), Assumption 12.2

**Regime.** i.i.d. linear IV observations with finite fourth moments, positive definite instrument second moment, full-column-rank instrument-regressor cross-moment, valid instruments, and positive definite weight matrix W (or random weight matrix converging in probability to W > 0), inherited: Assumption 12.2

**Delivers.** Asymptotic normality of the centered, root-n-scaled linear GMM estimator with sandwich covariance matrix (13.7).

**Statement.**
**Theorem 13.3 Asymptotic Distribution of GMM Estimator**. Under Assumption 12.2, as $n \rightarrow \infty, \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} . \qquad (13.7)
$$

**Proof.**
Then

$$
    \left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) 𝑾\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right) \underset{p}{\longrightarrow} 𝑸^{\prime} 𝑾 𝑸
$$

and

$$
    \left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) 𝑾\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right) \underset{d}{\rightarrow} 𝑸^{\prime} 𝑾 \mathrm{N}(0, \Omega) .
$$

We conclude:

**Note (addendum).** Mathematical completion (complete proof including random weight matrices and w.p.a. 1 invertibility): Under `Assumption 12.2` (inheriting `Assumption 12.1`: i.i.d. $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$, finite fourth moments, $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ with $\ell \ge k$, $𝔼[Z e] = 0$, and $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$), let $\widehat{𝑾}$ be either a fixed symmetric matrix $𝑾 \gt 0$ or a random symmetric $\ell \times \ell$ matrix satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$ for scalars $c _ {n} \gt 0$ (rescaling $\widehat{𝑾}$ by $c _ {n}$ leaves $\widehat{\beta} _ {\mathrm{gmm}}$ in (13.6) algebraically unchanged). (1) *Sample Jacobian limit and w.p.a. 1 invertibility*: Because $𝔼\Vert ZX^{\prime}\Vert _ {F} = 𝔼[\Vert Z\Vert\Vert X\Vert] \le (𝔼\Vert Z\Vert^{2}𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, the i.i.d. WLLN (`Theorem 6.2`) gives $\widehat{𝑸} := n^{-1}𝒁^{\prime}𝑿 \xrightarrow{p} 𝑸$. Since $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$, `Theorem A.4` implies $𝑸^{\prime}𝑾𝑸 \gt 0$, so `Theorem 6.6` (CMT) yields $\widehat{𝑴} _ {n} := \widehat{𝑸}^{\prime}(c _ {n}\widehat{𝑾})\widehat{𝑸} \xrightarrow{p} 𝑸^{\prime}𝑾𝑸 \gt 0$. Because $\lbrace A \in ℝ^{k \times k} : A = A^{\prime} \gt 0\rbrace$ is open, the event $E _ {n} := \lbrace c _ {n}\widehat{𝑾} \gt 0 \text{ and } \widehat{𝑴} _ {n} \gt 0\rbrace$ satisfies $ℙ(E _ {n}) \to 1$ (so $\widehat{\beta} _ {\mathrm{gmm}}$ exists uniquely w.p.a. 1) and $\widehat{𝑴} _ {n}^{-1} \xrightarrow{p} (𝑸^{\prime}𝑾𝑸)^{-1}$. (2) *Moment CLT and Slutsky closure*: Since $Z _ {i}e _ {i}$ are i.i.d. with $𝔼[Z _ {i}e _ {i}] = 0$ and $\mathop{\mathrm{tr}}\nolimits(\Omega) = 𝔼[\Vert Z\Vert^{2}e^{2}] \lt \infty$ (`Theorem 12.2`), the multivariate Lindeberg–Lévy CLT (`Theorem 6.3`) gives $n^{-1/2}𝒁^{\prime}𝒆 \xrightarrow{d} U \sim \mathrm{N}(0, \Omega)$ (for time-series MDS moments, replace `Theorem 6.3` by Hall and Heyde (1980, Theorem 3.2)). Substituting $𝒀 = 𝑿\beta + 𝒆$ on $E _ {n}$ gives $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) = \widehat{𝑴} _ {n}^{-1}\widehat{𝑸}^{\prime}(c _ {n}\widehat{𝑾})(n^{-1/2}𝒁^{\prime}𝒆)$, so `Theorem 6.7` (Slutsky/CMT) and `Theorem 5.2` (with $𝑾^{\prime} = 𝑾$) yield $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} (𝑸^{\prime}𝑾𝑸)^{-1}𝑸^{\prime}𝑾U \sim \mathrm{N}(0, 𝑽 _ {\beta})$ with $𝑽 _ {\beta} \gt 0$ in (13.7) (Hansen (1982, Theorem 3.1); Newey and McFadden (1994, Theorem 3.4); if $\mathop{\mathrm{rank}}\nolimits(𝑸) \lt k$, $𝑸^{\prime}𝑾𝑸$ is singular and Gaussian asymptotics fail).

**Note.** Section 13.7 states the probability limit of the weighted sample cross-product and the asymptotically normal limit of the weighted sample moment vector immediately before the theorem. The same limiting distribution applies when a random weight matrix $\widehat{𝑾}$ (rescaled if needed) converges in probability to a positive definite limit $𝑾$. Section 13.7 Distribution of GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 201-205; proof lines 187-199; manuscript p. 418.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L599-L854). Also: [`theorem_13_3_rescaled`](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L868-L900)

---

### Definition (13.8 efficient GMM estimator)

**Depends on:** Definition 13.1, Definition (13.5 overidentified linear IV moment model), Definition (13.7 linear GMM population matrices)

**Statement.**
When the GMM estimator $\widehat{\beta}$ is constructed with $𝑾=𝑾 _ {0}=\Omega^{-1}$ (or a weight matrix which is a consistent estimator of $𝑾 _ {0}$ ) we call it the **Efficient GMM** estimator:

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 \Omega^{-1} 𝒁^{\prime} 𝒀\right) .
$$

**Note (addendum).** Mathematical completion: Existence of the population efficient weight matrix $𝑾 _ {0} = \Omega^{-1}$ requires strict positive definiteness $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ (`Assumption 12.2`, item 4), which rules out both collinear instruments and a.s. vanishing moment combinations $v^{\prime}Ze = 0$ ($v \ne 0$). By positive scale invariance of (13.6), any sequence of symmetric weight matrices $\widehat{𝑾}$ satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} c\Omega^{-1}$ for scalars $c _ {n} \gt 0$ and constant $c \gt 0$ (including $(n^{-1}𝒁^{\prime}𝒁)^{-1} \xrightarrow{p} \sigma^{2}\Omega^{-1}$ under conditional homoskedasticity in `Theorem 13.6`) defines an asymptotically equivalent efficient GMM estimator.

**Note.** Section 13.6 gives the general linear GMM formula (13.6) into which $𝑾 _ {0} = \Omega^{-1}$ (or a consistent estimator $\widehat{𝑾} \xrightarrow{p} \Omega^{-1}$) is substituted. Section 13.8 Efficient GMM. Source passage: Ch_13/Ch_13.md, lines 215-219; manuscript p. 419.

---

### Theorem 13.4

**Depends on:** Theorem 13.3, Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices), Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with efficient weight matrix W = Omega^{-1} (or consistent estimator converging in probability to Omega^{-1}), inherited: Assumption 12.2

**Delivers.** Asymptotic normality of the efficient linear GMM estimator with covariance matrix (Q' Omega^{-1} Q)^{-1}.

**Statement.**
**Theorem 13.4 Asymptotic Distribution of GMM with Efficient Weight Matrix**. Under Assumption 12.2 and $𝑾=\Omega^{-1}$, as $n \rightarrow \infty, \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) \xrightarrow[d]{ }$ $\mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}$.

**Referenced equations:**

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} . \qquad (13.7)
$$

**Proof.**
Its asymptotic distribution takes a simpler form than in Theorem 13.3. By substituting $𝑾=𝑾 _ {0}=\Omega^{-1}$ into (13.7) we find

$$
    𝑽 _ {\beta}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}\left(𝑸^{\prime} \Omega^{-1} \Omega \Omega^{-1} 𝑸\right)\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} .
$$

This is the asymptotic variance of the efficient GMM estimator.

**Note (addendum).** Mathematical completion: Under `Assumption 12.2`, $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ ensures $𝑾 _ {0} = \Omega^{-1} \gt 0$ is symmetric positive definite (`Theorem A.4`), and $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ implies $𝑸^{\prime}\Omega^{-1}𝑸 = (\Omega^{-1/2}𝑸)^{\prime}(\Omega^{-1/2}𝑸) \gt 0$ is symmetric positive definite and invertible. Applying `Theorem 13.3` with $𝑾 = \Omega^{-1}$ (or any symmetric random weight matrix $\widehat{𝑾}$ satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} c\Omega^{-1}$ for $c \gt 0$) yields $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1})$. Furthermore, Chamberlain (1987, Proposition 2) proves that $(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$ is the semiparametric efficiency bound across *all* regular estimators when the sole maintained restriction on the data distribution is the unconditional moment condition $𝔼[Z _ {i}(Y _ {i} - X _ {i}^{\prime}\beta)] = 0$.

**Note.** Section 13.8 substitutes $𝑾 = \Omega^{-1}$ into (13.7) of Theorem 13.3 immediately before the theorem. Section 13.8 Efficient GMM. Source passage: Ch_13/Ch_13.md, lines 229-229; proof lines 221-227; manuscript p. 419.

**Note (references).** (1) Chamberlain, Gary (1987): “Asymptotic efficiency in estimation with conditional moment restrictions,” *Journal of Econometrics*, 34, 305-334. · [DOI 10.1016/0304-4076(87)90015-7](https://doi.org/10.1016/0304-4076%2887%2990015-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L904-L941)

---

### Theorem 13.5

**Depends on:** Theorem 13.3, Theorem 13.4, Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices), Exercise 13.4, Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 comparing any positive definite weight matrix W > 0 against Omega^{-1}, inherited: Assumption 12.2

**Delivers.** Positive semidefinite matrix optimality of the efficient GMM covariance matrix (Q' Omega^{-1} Q)^{-1} within the class of linear GMM estimators.

**Statement.**
**Theorem 13.5 Efficient GMM**. Under Assumption 12.2, for any $𝑾\gt0$,

$$
    \left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}-\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} \geq 0 .
$$

The inequality " $\geq$ " can be replaced with $\text{"}\gt$" if $𝑾 \neq \Omega^{-1}$. Thus if $\widehat{\beta} _ {\mathrm{gmm}}$ is the efficient GMM estimator and $\widetilde{\beta} _ {\text {gmm }}$ is another GMM estimator, then

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {\mathrm{gmm}}\right] \leq \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {\mathrm{gmm}}\right] .
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 13.4."

**Note (addendum).** The statement asserts that $\geq$ can be replaced by strict positive definiteness $\gt$ whenever $𝑾 \neq \Omega^{-1}$. Strict inequality fails whenever $𝑾 = c\Omega^{-1}$ for any scalar $c \gt 0$, and fails for every $𝑾 \gt 0$ in the just-identified case $\ell = k$, where both covariance matrices equal $(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$.

**Note (addendum).** Mathematical completion (omitted proof of Loewner optimality and exact equality/strictness characterizations): Assume $\Omega \in ℝ^{\ell \times \ell}$ is symmetric positive definite (${\Omega \gt 0}$), $𝑸 \in ℝ^{\ell \times k}$ has $\mathop{\mathrm{rank}}\nolimits(𝑸) = k \le \ell$ (guaranteed by `Assumption 12.2`), and $𝑾 \in ℝ^{\ell \times \ell}$ is any symmetric matrix for which $𝑸^{\prime}𝑾𝑸$ is nonsingular (automatically satisfied whenever $𝑾 \gt 0$; for asymmetric $𝑾$, replace the outer right factor by $𝑾^{\prime}$). *Proof via Schur complement and orthogonal projection*: Define $𝑭 := \Omega^{1/2}𝑾𝑸(𝑸^{\prime}𝑾𝑸)^{-1} \in ℝ^{\ell \times k}$ and $𝑯 := \Omega^{-1/2}𝑸 \in ℝ^{\ell \times k}$. Direct multiplication gives $𝑭^{\prime}𝑯 = (𝑸^{\prime}𝑾𝑸)^{-1}𝑸^{\prime}𝑾\Omega^{1/2}\Omega^{-1/2}𝑸 = 𝑰 _ {k}$, $𝑭^{\prime}𝑭 = (𝑸^{\prime}𝑾𝑸)^{-1}(𝑸^{\prime}𝑾\Omega 𝑾𝑸)(𝑸^{\prime}𝑾𝑸)^{-1} =: 𝑽(𝑾)$, and $𝑯^{\prime}𝑯 = 𝑸^{\prime}\Omega^{-1}𝑸 \gt 0$. Thus the $2k \times 2k$ Gram matrix $𝑮 := [𝑭, 𝑯]^{\prime}[𝑭, 𝑯] \ge 0$ with blocks $𝑮 _ {11} = 𝑽(𝑾)$, $𝑮 _ {12} = 𝑮 _ {21}^{\prime} = 𝑰 _ {k}$, and $𝑮 _ {22} = 𝑯^{\prime}𝑯 \gt 0$ is positive semidefinite (Horn and Johnson (2012, Theorem 7.2.7)), so taking the Schur complement of $𝑯^{\prime}𝑯 \gt 0$ via Horn and Johnson (2012, Result (Eq. 7.7.5)) immediately yields $𝑽(𝑾) - (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} = 𝑭^{\prime}𝑭 - (𝑯^{\prime}𝑯)^{-1} \ge 0$! Equivalently, letting $𝑷 _ {𝑯} := 𝑯(𝑯^{\prime}𝑯)^{-1}𝑯^{\prime}$ denote the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑯)$, $𝑭^{\prime}𝑯 = 𝑰 _ {k}$ implies $𝑭^{\prime}𝑷 _ {𝑯}𝑭 = (𝑯^{\prime}𝑯)^{-1}$, giving the exact residual-Gram identity $𝑽(𝑾) - (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} = [(𝑰 _ {\ell} - 𝑷 _ {𝑯})𝑭]^{\prime}[(𝑰 _ {\ell} - 𝑷 _ {𝑯})𝑭] \ge 0$ (Hansen (1982, Theorem 3.2); Newey and McFadden (1994, Theorem 5.2)). This identity sharpens the addendum into two exact iff criteria: (1) *Equality* $𝑽(𝑾) = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$ holds if and only if $(𝑰 _ {\ell} - 𝑷 _ {𝑯})𝑭 = 0 \iff \mathop{\mathrm{col}}\nolimits(\Omega 𝑾𝑸) = \mathop{\mathrm{col}}\nolimits(𝑸) \iff 𝑸^{\prime}𝑾 = 𝑪𝑸^{\prime}\Omega^{-1}$ for some nonsingular $𝑪 \in ℝ^{k \times k}$ (Newey and McFadden (1994, Result (Eq. 5.4))), which holds for $𝑾 = c\Omega^{-1}$ ($c \ne 0$) and for *every* nonsingular $𝑾$ when $\ell = k$; (2) *Strict positive definiteness* $𝑽(𝑾) - (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} \gt 0$ holds if and only if $\mathop{\mathrm{col}}\nolimits(\Omega 𝑾𝑸) \cap \mathop{\mathrm{col}}\nolimits(𝑸) = \lbrace0\rbrace$ (which is *impossible* whenever $k \lt \ell \lt 2k$, because $\mathop{\mathrm{rank}}\nolimits(𝑰 _ {\ell} - 𝑷 _ {𝑯}) = \ell - k \lt k$ bounds the rank of the $k \times k$ difference matrix strictly below $k$!).

**Note.** The book defers the proof to Exercise 13.4, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.8 Efficient GMM. Source passage: Ch_13/Ch_13.md, lines 231-241; manuscript p. 419.

**Note (references).** (1) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L945-L1280)

---

[Next part](part_02.md)
