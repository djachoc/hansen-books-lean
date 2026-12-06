[Econometrics: records](../README.md) / [`ch08`](../ch08.md) / part 1 of 5

### Definition (8.1 exclusion restriction)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
In the linear projection model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0
    \end{aligned}
$$

a common task is to impose a constraint on the coefficient vector $\beta$. For example, partitioning $X^{\prime}= \left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ and $\beta^{\prime}=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)$ a typical constraint is an exclusion restriction of the form $\beta _ {2}=0$. In this case the constrained model is

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+e \cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

At first glance this appears the same as the linear projection model but there is one important difference: the error $e$ is uncorrelated with the entire regressor vector $X^{\prime}=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ not just the included regressor $X _ {1}$.

The constraint $\beta _ {2}=0$ discussed above is a special case of the constraint (8.1) with

$$
    𝑹=\binom{0}{𝑰 _ {k _ {2}}}, \qquad (8.2)
$$

a selector matrix, and $𝒄=0$.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Partitioning $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$ and $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$ with $k _ {1} \ge 1$, $k _ {2} \ge 1$, and $k _ {1} + k _ {2} = k$, well-posedness of the population linear projection requires $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$ (`Assumption 7.1`). Structurally, imposing $\beta _ {2} = 0$ alongside the full orthogonality condition $𝔼[X e] = 0$ subjects the $k _ {1}$ free parameters $\beta _ {1}$ to $k = k _ {1} + k _ {2}$ moment equations $𝔼[X _ {1}(Y - X _ {1}^{\prime}\beta _ {1})] = 0$ and $𝔼[X _ {2}(Y - X _ {1}^{\prime}\beta _ {1})] = 0$ ($k _ {2}$ overidentifying restrictions), whereas the short linear projection of $Y$ on $X _ {1}$ alone imposes only $𝔼[X _ {1}e _ {1}] = 0$; the selector matrix $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime} \in ℝ^{k \times k _ {2}}$ satisfies $𝑹^{\prime}𝑹 = 𝑰 _ {k _ {2}}$, so $\mathop{\mathrm{rank}}\nolimits(𝑹) = k _ {2} = q \lt k$.

**Note.** Section 8.1 Introduction. Source passage: Ch_08/Ch_08.md, lines 7-25, 41-47; manuscript p. 196.

---

### Definition (8.1 linear constraints)

**Depends on:** none

**Statement.**
In general, a set of $q$ linear constraints on $\beta$ takes the form

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

where $𝑹$ is $k \times q, \mathop{\mathrm{rank}}\nolimits(𝑹)=q\lt k$, and $𝒄$ is $q \times 1$. The assumption that $𝑹$ is full rank means that the constraints are linearly independent (there are no redundant or contradictory constraints). We define the restricted parameter space $B$ as the set of values of $\beta$ which satisfy (8.1), that is

$$
    B=\left\lbrace\beta: 𝑹^{\prime} \beta=𝒄\right\rbrace .
$$

Sometimes we will call (8.1) a **constraint** and sometimes a **restriction**. They are the same thing. Similarly sometimes we will call estimators which satisfy (8.1) **constrained estimators** and sometimes **restricted estimators**. They mean the same thing.

**Note (addendum).** Mathematical completion: For $𝑹 \in ℝ^{k \times q}$ and $𝒄 \in ℝ^{q}$ ($1 \le q \le k$; the boundary case $q = k$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = k$ is also algebraically valid and collapses $B$ to the singleton $\lbrace(𝑹^{\prime})^{-1}𝒄\rbrace$), full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ implies that the linear map $\beta \mapsto 𝑹^{\prime}\beta$ is surjective onto $ℝ^{q}$ with $𝑹^{\prime}𝑹 \gt 0$. Consequently, the restricted parameter space $B = \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ is a nonempty closed convex affine subspace of dimension $k - q$ admitting the explicit affine parameterization $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta : \theta \in ℝ^{k-q}\rbrace$, where $\beta _ {0} = 𝑹(𝑹^{\prime}𝑹)^{-1}𝒄 \in B$ and the columns of $𝑹 _ {\perp} \in ℝ^{k \times (k-q)}$ form a basis of $\ker(𝑹^{\prime})$. By the Rouché–Capelli theorem, dropping $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ allows either contradictory constraints ($𝒄 \notin \mathop{\mathrm{col}}\nolimits(𝑹^{\prime})$, so $B = \emptyset$, e.g. $𝑹 = (1, 1)$ with $𝒄 = (0, 1)^{\prime}$) or redundant constraints under which $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹$ is singular.

**Note.** Section 8.1 Introduction. Source passage: Ch_08/Ch_08.md, lines 27-39; manuscript p. 196.

---

### Definition (8.2 constrained least squares)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
An intuitively appealing method to estimate a constrained linear projection is to minimize the least squares criterion subject to the constraint $𝑹^{\prime} \beta=𝒄$.

The constrained least squares estimator is

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

where

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}=𝒀^{\prime} 𝒀-2 𝒀^{\prime} 𝑿 \beta+\beta^{\prime} 𝑿^{\prime} 𝑿 \beta . \qquad (8.4)
$$

The estimator $\widetilde{\beta} _ {\text {cls }}$ minimizes the sum of squared errors over all $\beta \in B$, or equivalently such that the restriction (8.1) holds. We call $\widetilde{\beta} _ {\text {cls }}$ the **constrained least squares** (CLS) estimator. We use the convention of using a tilde “~” rather than a hat “^” to indicate that $\widetilde{\beta} _ {\text {cls }}$ is a restricted estimator in contrast to the unrestricted least squares estimator $\widehat{\beta}$ and write it as $\widetilde{\beta} _ {\text {cls }}$ to be clear that the estimation method is CLS.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: Writing $\widetilde{\beta} _ {\mathrm{cls}} = \mathop{\mathrm{argmin}}\nolimits _ {𝑹^{\prime}\beta = 𝒄} \mathop{\mathrm{SSE}}\nolimits(\beta)$ as a unique vector requires existence and uniqueness of the minimizer on $B = \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$. When $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (so $B \ne \emptyset$ is closed and affine) and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (requiring $n \ge k$, so $𝑿^{\prime}𝑿 \gt 0$), $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits(\beta)$ is continuous, strictly convex, and coercive on $ℝ^{k}$, guaranteeing a unique global minimizer on $B$. More generally, even if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, parameterizing $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta : \theta \in ℝ^{k-q}\rbrace$ with $\mathop{\mathrm{col}}\nolimits(𝑹 _ {\perp}) = \ker(𝑹^{\prime})$ shows that $\widetilde{\beta} _ {\mathrm{cls}}$ exists and is unique on $B$ if and only if $\ker(𝑿) \cap \ker(𝑹^{\prime}) = \lbrace0\rbrace$ (equivalently $𝑹 _ {\perp}^{\prime}𝑿^{\prime}𝑿𝑹 _ {\perp} \gt 0$, or $\mathop{\mathrm{rank}}\nolimits[𝑿^{\prime}, 𝑹]^{\prime} = k$); if a nonzero $d \in \ker(𝑿) \cap \ker(𝑹^{\prime})$ exists, then $\beta + td \in B$ and $\mathop{\mathrm{SSE}}\nolimits(\beta + td) = \mathop{\mathrm{SSE}}\nolimits(\beta)$ for all $t \in ℝ$, destroying uniqueness.

**Note.** Section 8.2 Constrained Least Squares. Source passage: Ch_08/Ch_08.md, lines 57-71; manuscript p. 197.

---

### Result (8.2 closed-form CLS estimator)

**Depends on:** Definition (8.2 constrained least squares)

**Regime.** Deterministic least squares with full-column-rank design and independent linear constraints. No moment condition.

**Delivers.** Closed-form CLS coefficients in terms of OLS, the design and the restrictions.

**Statement.**
Substituting this expression into (8.6) and solving for $\widetilde{\beta} _ {\text {cls }}$ we find the solution to the constrained minimization problem (8.3)

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.8)
$$

(See Exercise 8.5 to verify that (8.8) satisfies (8.1).)

This is a general formula for the CLS estimator. It also can be written as

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.9)
$$

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Proof.**
One method to find the solution to (8.3) is the technique of Lagrange multipliers. The problem (8.3) is equivalent to finding the critical points of the Lagrangian

$$
    ℒ(\beta, \lambda)=\frac{1}{2} \mathop{\mathrm{SSE}}\nolimits(\beta)+\lambda^{\prime}\left(𝑹^{\prime} \beta-𝒄\right) \qquad (8.5)
$$

over $(\beta, \lambda)$ where $\lambda$ is an $s \times 1$ vector of Lagrange multipliers. The solution is a saddlepoint. The Lagrangian is minimized over $\beta$ while maximized over $\lambda$. The first-order conditions for the solution of (8.5) are

$$
    \frac{\partial}{\partial \beta} ℒ\left(\tilde{\beta} _ {\text {cls }}, \tilde{\lambda} _ {\text {cls }}\right)=-𝑿^{\prime} 𝒀+𝑿^{\prime} 𝑿 \tilde{\beta} _ {\text {cls }}+𝑹 \tilde{\lambda} _ {\text {cls }}=0 \qquad (8.6)
$$

and

$$
    \frac{\partial}{\partial \lambda} ℒ\left(\widetilde{\beta} _ {\text {cls }}, \widetilde{\lambda} _ {\text {cls }}\right)=𝑹^{\prime} \widetilde{\beta}-𝒄=0 . \qquad (8.7)
$$

Premultiplying (8.6) by $𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}$ we obtain

$$
    -𝑹^{\prime} \widehat{\beta}+𝑹^{\prime} \widetilde{\beta} _ {\mathrm{cls}}+𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹 \widetilde{\lambda} _ {\mathrm{cls}}=0
$$

where $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀$ is the unrestricted least squares estimator. Imposing $𝑹^{\prime} \widetilde{\beta} _ {\text {cls }}-𝒄=0$ from (8.7) and solving for $\widetilde{\lambda} _ {\text {cls }}$ we find

$$
    \tilde{\lambda} _ {\mathrm{cls}}=\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) .
$$

Notice that $\left(𝑿^{\prime} 𝑿\right)^{-1}\gt0$ and $𝑹$ full rank imply that $𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\gt0$ and is hence invertible. (See Section A.10.)

**Note (printed slip).** The Lagrange multiplier dimension is printed as s × 1. The restriction has q components.

**Note (addendum).** Mathematical completion (global unique optimality without second-order heuristics): Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$. Then $𝑿^{\prime}𝑿 \gt 0$ implies $(𝑿^{\prime}𝑿)^{-1} \gt 0$, and full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ gives $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹 \gt 0$ (`Theorem A.4`; Horn and Johnson (2012, Observation 7.1.8); if $\mathop{\mathrm{rank}}\nolimits(𝑹) \lt q$, $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹$ is singular and (8.8) is undefined). Because the printed derivation checks only the stationary equations (8.6)–(8.7), we establish feasibility and unique global optimality algebraically: first, premultiplying (8.8) by $𝑹^{\prime}$ gives $𝑹^{\prime}\widetilde{\beta} _ {\mathrm{cls}} = 𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - [𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹][𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄) = 𝒄$ (completing the check deferred to `Exercise 8.5`), and substituting $𝑿^{\prime}𝑿 = n\widehat{𝑸} _ {XX}$ cancels $n^{-1}$ against $n$ to yield (8.9). Second, using $𝒀 - 𝑿\beta = \widehat{𝒆} - 𝑿(\beta - \widehat{\beta} _ {\mathrm{ols}})$ with $𝑿^{\prime}\widehat{𝒆} = 0$ (`Theorem 3.1`) gives the exact quadratic identity $\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}}) + (\beta - \widehat{\beta} _ {\mathrm{ols}})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta} _ {\mathrm{ols}})$ for all $\beta \in ℝ^{k}$. For any feasible $\beta \in B$ ($𝑹^{\prime}\beta = 𝒄$, so $𝑹^{\prime}(\beta - \widetilde{\beta} _ {\mathrm{cls}}) = 0$), splitting $\beta - \widehat{\beta} _ {\mathrm{ols}} = (\beta - \widetilde{\beta} _ {\mathrm{cls}}) + (\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}})$ and using $(𝑿^{\prime}𝑿)(\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}}) = -𝑹\widetilde{\lambda} _ {\mathrm{cls}}$ eliminates the cross term $(\beta - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}(𝑿^{\prime}𝑿)(\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}}) = -[(\beta - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}𝑹]\widetilde{\lambda} _ {\mathrm{cls}} = 0$, yielding $\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) + (\beta - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widetilde{\beta} _ {\mathrm{cls}}) \ge \mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}})$ with equality iff $\beta = \widetilde{\beta} _ {\mathrm{cls}}$ (and $\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}}) = (𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄)^{\prime}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄) \ge 0$), as well as the global saddle-point inequalities $ℒ(\widetilde{\beta} _ {\mathrm{cls}}, \lambda) = ℒ(\widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\lambda} _ {\mathrm{cls}}) \le ℒ(\beta, \widetilde{\lambda} _ {\mathrm{cls}})$ for all $(\beta, \lambda) \in ℝ^{k} \times ℝ^{q}$.

**Note.** Section 8.2 derives the first-order conditions and solves for the multiplier immediately before substituting into the formula for CLS. Section 3.6 defines the hatted regressor second-moment matrix in (8.9) as the sample average of the regressor outer products. Section 8.2 Constrained Least Squares. Source passage: Ch_08/Ch_08.md, lines 105-117; proof lines 73-103; manuscript p. 198.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L217-L278). Also: [`result_8_2_closed_form_cls_estimator_sse_gap`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1634-L1651)

---

### Definition (8.2 CLS residuals)

**Depends on:** Definition (8.2 constrained least squares)

**Statement.**
The CLS residuals are $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {cls }}$ and are written in vector notation as $\widetilde{𝒆}$.

**Note (addendum).** Mathematical completion: In stacked vector form $\widetilde{𝒆} = 𝒀 - 𝑿\widetilde{\beta} _ {\mathrm{cls}} = \widehat{𝒆} + 𝑿(\widehat{\beta} _ {\mathrm{ols}} - \widetilde{\beta} _ {\mathrm{cls}}) \in ℝ^{n}$. Unlike the unrestricted OLS residuals $\widehat{𝒆}$ (which satisfy $𝑿^{\prime}\widehat{𝒆} = 0$), (8.6) implies $𝑿^{\prime}\widetilde{𝒆} = 𝑹\widetilde{\lambda} _ {\mathrm{cls}} = 𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄)$, which is generally nonzero unless $𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} = 𝒄$; instead, orthogonality holds along constraint-null directions $𝒗 \in \ker(𝑹^{\prime})$, where $𝒗^{\prime}𝑿^{\prime}\widetilde{𝒆} = 0$ (in particular, $\sum _ {i=1}^{n}\widetilde{e} _ {i} = 0$ holds whenever $𝑿$ contains an unconstrained intercept whose coordinate unit vector $e _ {j}$ satisfies $𝑹^{\prime}e _ {j} = 0$, whereas restricting the intercept generally leaves $\sum _ {i=1}^{n}\widetilde{e} _ {i} \ne 0$).

**Note.** Section 8.2 uses observation i of the outcome and regressor vector and writes the stacked residuals as a column vector. Section 8.2 Constrained Least Squares. Source passage: Ch_08/Ch_08.md, lines 119-119; manuscript p. 198.

---

### Result (8.3 CLS under an exclusion restriction)

**Depends on:** Result (8.2 closed-form CLS estimator), Definition (8.1 exclusion restriction)

**Regime.** Deterministic least squares with a zero restriction on the second coefficient block and invertible sample cross-products. No moment condition.

**Delivers.** The first block equals the OLS regression on the retained regressors and the excluded block is zero.

**Statement.**
While (8.8) is a general formula for CLS, in most cases the estimator can be found by applying least squares to a reparameterized equation. To illustrate let us return to the first example presented at the beginning of the chapter – a simple exclusion restriction. Recall that the unconstrained model is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e, \qquad (8.10)
$$

the exclusion restriction is $\beta _ {2}=0$, and the constrained equation is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+e . \qquad (8.11)
$$

In this setting the CLS estimator is OLS of $Y$ on $X _ {1}$. (See Exercise 8.1.) We can write this as

$$
    \widetilde{\beta} _ {1}=\left(\sum _ {i=1}^{n} X _ {1 i} X _ {1 i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {1 i} Y _ {i}\right) . \qquad (8.12)
$$

The CLS estimator of the entire vector $\beta^{\prime}=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)$ is

$$
    \widetilde{\beta}=\binom{\widetilde{\beta} _ {1}}{0} . \qquad (8.13)
$$

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.8)
$$

$$
    𝑹=\binom{0}{𝑰 _ {k _ {2}}}, \qquad (8.2)
$$

$$
    \widehat{𝑸} _ {X X}^{-1}=\left[\begin{array}{ll}
    \widehat{𝑸} _ {11} & \widehat{𝑸} _ {12} \cr
    \widehat{𝑸} _ {21} & \widehat{𝑸} _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{cc}
    \widehat{𝑸}^{11} & \widehat{𝑸}^{12} \cr
    \widehat{𝑸}^{21} & \widehat{𝑸}^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    \widehat{𝑸} _ {11 \cdot 2}^{-1} & -\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \cr
    -\widehat{𝑸} _ {22 \cdot 1}^{-1} \widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} & \widehat{𝑸} _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (3.39)
$$

**Proof.**
It is not immediately obvious but (8.8) and (8.13) are algebraically identical. To see this the first component of (8.8) with (8.2) is

$$
    \widetilde{\beta} _ {1}=\left(\begin{array}{ll}
    𝑰 _ {k _ {2}} & 0
    \end{array}\right)\left[\widehat{\beta}-\widehat{𝑸} _ {X X}^{-1}\binom{0}{𝑰 _ {k _ {2}}}\left[\left(\begin{array}{ll}
    0 & 𝑰 _ {k _ {2}}
    \end{array}\right) \widehat{𝑸} _ {X X}^{-1}\binom{0}{𝑰 _ {k _ {2}}}\right]^{-1}\left(\begin{array}{ll}
    0 & 𝑰 _ {k _ {2}}
    \end{array}\right) \widehat{\beta}\right] .
$$

Using (3.39) this equals

$$
    \begin{aligned}
    \widetilde{\beta} _ {1} & =\widehat{\beta} _ {1}-\widehat{𝑸}^{12}\left(\widehat{𝑸}^{22}\right)^{-1} \widehat{\beta} _ {2} \cr
    & =\widehat{\beta} _ {1}+\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {22 \cdot 1} \widehat{\beta} _ {2} \cr
    & =\widehat{𝑸} _ {11 \cdot 2}^{-1}\left(\widehat{𝑸} _ {1 Y}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {2 Y}\right) \cr
    & +\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {22 \cdot 1} \widehat{𝑸} _ {22 \cdot 1}^{-1}\left(\widehat{𝑸} _ {2 y}-\widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}\right) \cr
    & =\widehat{𝑸} _ {11 \cdot 2}^{-1}\left(\widehat{𝑸} _ {1 Y}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {21} \widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}\right) \cr
    & =\widehat{𝑸} _ {11 \cdot 2}^{-1}\left(\widehat{𝑸} _ {11}-\widehat{𝑸} _ {12} \widehat{𝑸} _ {22}^{-1} \widehat{𝑸} _ {21}\right) \widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y} \cr
    & =\widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}
    \end{aligned}
$$

which is (8.13) as originally claimed.

**Note (printed slip).** The first block selector prints I with subscript k₂ where the retained block has size k₁.

**Note (addendum).** Mathematical completion: Distinguish the direct minimization regime from the block-formula regime: (1) *Direct minimization* (completing the argument deferred to `Exercise 8.1`): restricting $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime}$ to $B = \lbrace(\beta _ {1}^{\prime}, 0^{\prime})^{\prime} : \beta _ {1} \in ℝ^{k _ {1}}\rbrace$ reduces the objective to $\mathop{\mathrm{SSE}}\nolimits(\beta _ {1}, 0) = \Vert 𝒀 - 𝑿 _ {1}\beta _ {1}\Vert^{2} = \Vert 𝒀 - 𝑿 _ {1}\widetilde{\beta} _ {1}\Vert^{2} + (\beta _ {1} - \widetilde{\beta} _ {1})^{\prime}(𝑿 _ {1}^{\prime}𝑿 _ {1})(\beta _ {1} - \widetilde{\beta} _ {1})$, which requires only $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ ($n \ge k _ {1}$, $\widehat{𝑸} _ {11} \gt 0$, even if $𝑿 _ {2}$ is collinear) to uniquely yield (8.12)–(8.13). (2) *Equivalence with (8.8)*: the block derivation requires full design rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k = k _ {1} + k _ {2}$ ($\widehat{𝑸} _ {XX} \gt 0$), which guarantees $\widehat{𝑸} _ {11} \gt 0$, $\widehat{𝑸} _ {22} \gt 0$, and positive definite Schur complements $\widehat{𝑸} _ {11 \cdot 2} \gt 0$ and $\widehat{𝑸} _ {22 \cdot 1} \gt 0$ (Horn and Johnson (2012, Result (Eq. 7.7.5))). In lines 3–4 of the display (where $\widehat{𝑸} _ {2y}$ prints lowercase $y$ for $\widehat{𝑸} _ {2Y}$), the partitioned OLS subvectors $\widehat{\beta} _ {1} = \widehat{𝑸} _ {11 \cdot 2}^{-1}(\widehat{𝑸} _ {1Y} - \widehat{𝑸} _ {12}\widehat{𝑸} _ {22}^{-1}\widehat{𝑸} _ {2Y})$ and $\widehat{\beta} _ {2} = \widehat{𝑸} _ {22 \cdot 1}^{-1}(\widehat{𝑸} _ {2Y} - \widehat{𝑸} _ {21}\widehat{𝑸} _ {11}^{-1}\widehat{𝑸} _ {1Y})$ come from $\widehat{\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY}$ and (3.39) (`Theorem 3.4`); for the omitted second block of (8.8), premultiplying (8.9) by $(0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})$ gives $\widetilde{\beta} _ {2} = \widehat{\beta} _ {2} - \widehat{𝑸}^{22}(\widehat{𝑸}^{22})^{-1}\widehat{\beta} _ {2} = 0$, confirming (8.13) in full.

**Note.** Section 8.3 expands the first block of the general CLS formula and simplifies it using the partitioned inverse identity (3.39). Exercise 8.1 asks for the direct minimization argument. Section 8.3 Exclusion Restriction. Source passage: Ch_08/Ch_08.md, lines 130-152; proof lines 154-180; manuscript p. 199.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L282-L383)

---

### Theorem 8.1

**Depends on:** Result (8.2 closed-form CLS estimator), Definition (8.2 CLS residuals), Exercise 8.6

**Regime.** Deterministic least squares under the full-rank linear restriction (8.1), with invertible design cross-product. No moment condition.

**Delivers.** Linear identities for the coefficient and residual errors, and symmetry, idempotence and trace of the restricted residual matrix.

**Statement.**
**Theorem 8.1** The CLS estimator satisfies

1. $𝑹^{\prime} \widehat{\beta}-𝒄=𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆$
2. $\widetilde{\beta} _ {\mathrm{cls}}-\beta=\left(\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}-𝑨 𝑿^{\prime}\right) 𝒆$
3. $\widetilde{𝒆}=\left(𝑰-𝑷+𝑿 𝑨 𝑿^{\prime}\right) 𝒆$
4. $𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}$ is symmetric and idempotent
5. $\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {n}-𝑷+𝑿 𝑨 𝑿^{\prime}\right)=n-k+q$

where $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ and $𝑨=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}$.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.6."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.1`): Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $𝑿^{\prime}𝑿 \gt 0$), and $𝑹 \in ℝ^{k \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ (so $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹 \gt 0$). Crucially, while Parts 4–5 are pure matrix identities depending only on $(𝑿, 𝑹)$, Parts 1–3 additionally require the linear decomposition $𝒀 = 𝑿\beta + 𝒆$ at a vector $\beta \in ℝ^{k}$ satisfying $𝑹^{\prime}\beta = 𝒄$ (if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, Part 1 acquires the nonzero shift $𝒄^{\ast} - 𝒄$). *Proof*: (1) Substituting $\widehat{\beta} - \beta = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒆$ (`Result (4.5 OLS error decomposition)`) and $𝒄 = 𝑹^{\prime}\beta$ gives $𝑹^{\prime}\widehat{\beta} - 𝒄 = 𝑹^{\prime}(\widehat{\beta} - \beta) = 𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒆$. (2) Subtracting $\beta$ from (8.8) and inserting Part 1 yields $\widetilde{\beta} _ {\mathrm{cls}} - \beta = (\widehat{\beta} - \beta) - (𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒆 = ((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} - 𝑨𝑿^{\prime})𝒆$. (3) Using $𝒀 = 𝑿\beta + 𝒆$ and Part 2 gives $\widetilde{𝒆} = 𝒀 - 𝑿\widetilde{\beta} _ {\mathrm{cls}} = 𝒆 - 𝑿(\widetilde{\beta} _ {\mathrm{cls}} - \beta) = (𝑰 _ {n} - 𝑷 + 𝑿𝑨𝑿^{\prime})𝒆$. (4) Put $𝑴 _ {\mathrm{cls}} := 𝑰 _ {n} - 𝑷 + 𝑷 _ {R}$ with $𝑷 _ {R} := 𝑿𝑨𝑿^{\prime}$. Symmetry $𝑴 _ {\mathrm{cls}}^{\prime} = 𝑴 _ {\mathrm{cls}}$ follows from $𝑷^{\prime} = 𝑷$ and $𝑨^{\prime} = 𝑨$. Since $𝑷^{2} = 𝑷$, $𝑷𝑿 = 𝑿$ (hence $(𝑰 _ {n} - 𝑷)𝑷 _ {R} = 𝑷 _ {R}(𝑰 _ {n} - 𝑷) = 0$), and $𝑨(𝑿^{\prime}𝑿)𝑨 = 𝑨$ (hence $𝑷 _ {R}^{2} = 𝑿𝑨(𝑿^{\prime}𝑿)𝑨𝑿^{\prime} = 𝑷 _ {R}$), orthogonal addition of projections gives $𝑴 _ {\mathrm{cls}}^{2} = (𝑰 _ {n} - 𝑷)^{2} + 𝑷 _ {R}^{2} = 𝑴 _ {\mathrm{cls}}$. (5) By linearity and cyclic invariance of trace (`Definition (A.5 trace)`; `Result (A.5 trace of a matrix product)`), $\mathop{\mathrm{tr}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝑿) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {k}) = k$ and $\mathop{\mathrm{tr}}\nolimits(𝑿𝑨𝑿^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑨𝑿^{\prime}𝑿) = \mathop{\mathrm{tr}}\nolimits([𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {q}) = q$, so $\mathop{\mathrm{tr}}\nolimits(𝑴 _ {\mathrm{cls}}) = n - k + q$ (which also equals $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {\mathrm{cls}})$ by Magnus and Neudecker (2019, Theorem 1.21)).

**Note.** The book defers the proof to Exercise 8.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 200-208; manuscript p. 200.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L421-L527)

---

### Theorem 8.2

**Depends on:** Definition (8.2 constrained least squares), Definition (8.1 linear constraints), Theorem 8.1, Exercise 8.7

**Regime.** Linear regression with conditional mean-zero errors and the correct full-rank linear restriction (8.1).

**Delivers.** Conditional unbiasedness of CLS given the design.

**Statement.**
**Theorem 8.2** In the linear regression model (8.14)-(8.15) under (8.1), $𝔼\left[\widetilde{\beta} _ {\text {cls }} \mid 𝑿\right]=\beta$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.7."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.2`): Assume $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, $𝔼\vert e _ {i}\vert \lt \infty$ ($i = 1, \dots, n$), and full-design strict exogeneity $𝔼[𝒆 \mid 𝑿] = 0$ a.s. (which follows from rowwise $𝔼[e _ {i} \mid X _ {i}] = 0$ in (8.15) under mutual independence across $i$ as in `Assumption 4.1`, whereas in dynamic autoregressions $Y _ {i} = \beta Y _ {i-1} + e _ {i}$ with $𝔼[e _ {i} \mid Y _ {i-1}] = 0$ alone, $𝔼[𝒆 \mid 𝑿] \ne 0$ and finite-sample unbiasedness fails; likewise, if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, $𝔼[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \beta - (𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝒄^{\ast} - 𝒄) \ne \beta$). *Proof*: On the $\text{probability-}{1}$ event $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, the matrix $𝑳(𝑿) := (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} - 𝑨𝑿^{\prime}$ is $\sigma(𝑿)$-measurable and finite. Taking conditional expectations in part 2 of `Theorem 8.1` via linearity and the conditioning theorem (`Theorem 2.3`) yields $𝔼[\widetilde{\beta} _ {\mathrm{cls}} - \beta \mid 𝑿] = 𝑳(𝑿)𝔼[𝒆 \mid 𝑿] = 0$ a.s., whence $𝔼[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \beta$ a.s.

**Note.** The book defers the proof to Exercise 8.7, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 214-214; manuscript p. 200.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L665-L938). Also: [`theorem_8_2`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L634-L658)

---

### Theorem 8.3

**Depends on:** Definition (8.2 constrained least squares), Definition (8.1 linear constraints), Exercise 8.8

**Regime.** Linear regression with conditional mean-zero errors, constant conditional second moment and the correct linear restriction (8.1).

**Delivers.** Conditional covariance matrix of CLS under homoskedasticity.

**Statement.**
**Theorem 8.3** In the homoskedastic linear regression model (8.14)-(8.15) with $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$, under (8.1),

$$
    \begin{aligned}
    𝑽 _ {\widetilde{\beta}}^{0} & =\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right] \cr
    & =\left(\left(𝑿^{\prime} 𝑿\right)^{-1}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \sigma^{2} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.8."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.3`): Assume $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, strict exogeneity $𝔼[𝒆 \mid 𝑿] = 0$ a.s., and spherical conditional error covariance $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ with $\sigma^{2} \in [0, \infty)$ (which follows from $𝔼[e _ {i} \mid X _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$ under cross-observation independence `Assumption 4.1`; without conditional uncorrelation $𝔼[e _ {i}e _ {\ell} \mid 𝑿] = 0$ for $i \ne \ell$, constant marginal conditional variance alone does not yield $\sigma^{2}𝑰 _ {n}$). *Proof*: Set $𝑳 := ((𝑿^{\prime}𝑿)^{-1} - 𝑨)𝑿^{\prime}$, where $𝑨 = (𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}$. By `Theorem 8.2` and part 2 of `Theorem 8.1`, $\widetilde{\beta} _ {\mathrm{cls}} - 𝔼[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \widetilde{\beta} _ {\mathrm{cls}} - \beta = 𝑳𝒆$. For any conditional covariance $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝑫$, $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = 𝑳𝑫𝑳^{\prime}$. Under $𝑫 = \sigma^{2}𝑰 _ {n}$, expanding $𝑳𝑳^{\prime} = ((𝑿^{\prime}𝑿)^{-1} - 𝑨)(𝑿^{\prime}𝑿)((𝑿^{\prime}𝑿)^{-1} - 𝑨)$ and using $𝑨(𝑿^{\prime}𝑿)𝑨 = 𝑨$ gives $((𝑿^{\prime}𝑿)^{-1} - 𝑨) - 𝑨 + 𝑨 = (𝑿^{\prime}𝑿)^{-1} - 𝑨$, proving $𝑽 _ {\widetilde{\beta}}^{0} = ((𝑿^{\prime}𝑿)^{-1} - 𝑨)\sigma^{2}$. Note that $𝑽 _ {\widetilde{\beta}}^{0} \ge 0$ has rank $k - q$ (for $\sigma^{2} \gt 0$) with null space $\mathop{\mathrm{col}}\nolimits(𝑹)$, and parameterizing $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta\rbrace$ in `Theorem 4.4` shows $\widetilde{\beta} _ {\mathrm{cls}}$ attains the minimum conditional covariance matrix among all unbiased estimators of $\beta \in B$.

**Note.** The book defers the proof to Exercise 8.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 220-227; manuscript p. 200.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L940-L963). Also: [`theorem_8_3_posSemidef`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L965-L1021), [`theorem_8_3_mulVec_eq_zero_iff`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1023-L1058)

---

[Next part](part_02.md)
