[Econometrics: records](../README.md) / [`ch02`](../ch02.md) / part 3 of 4

### Definition (2.18 linear projection model)

**Depends on:** Definition 2.5, Definition (2.18 projection error), Assumption 2.1

**Statement.**
**Linear Projection Model**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[X e] & =0 \cr
    \beta & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]
    \end{aligned}
$$

**Note.** Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1103-1111; manuscript p. 37.

---

### Result (2.18 invertibility and identification)

**Depends on:** Assumption 2.1, Definition 2.5, Result (2.18 explicit linear projection)

**Regime.** Population linear projection with a finite regressor second-moment matrix. Positive definiteness gives invertibility.

**Delivers.** Identification of the projection coefficient when the design matrix is invertible and multiplicity when it is singular.

**Statement.**
**Invertibility and Identification**

The linear projection coefficient $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ exists and is unique as long as the $k \times k$ matrix $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is invertible. The matrix $𝑸 _ {X X}$ is often called the **design matrix** as in experimental settings the researcher is able to control $𝑸 _ {X X}$ by manipulating the distribution of the regressors $X$.

**Proof.**
Observe that for any non-zero $\alpha \in ℝ^{k}$,

$$
    \alpha^{\prime} 𝑸 _ {X X} \alpha=𝔼\left[\alpha^{\prime} X X^{\prime} \alpha\right]=𝔼\left[\left(\alpha^{\prime} X\right)^{2}\right] \geq 0
$$

so $𝑸 _ {X X}$ by construction is positive semi-definite, conventionally written as $𝑸 _ {X X} \geq 0$. The assumption that it is positive definite means that this is a strict inequality, $𝔼\left[\left(\alpha^{\prime} X\right)^{2}\right]\gt0$. This is conventionally written as $𝑸 _ {X X}\gt0$. This condition means that there is no non-zero vector $\alpha$ such that $\alpha^{\prime} X=0$ identically. Positive definite matrices are invertible. Thus when $𝑸 _ {X X}\gt0$ then $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ exists and is uniquely defined. In other words, if we can exclude the possibility that a linear function of $X$ is degenerate, then $\beta$ is uniquely defined.

Theorem 2.5 shows that the linear projection coefficient $\beta$ is **identified** (uniquely determined) under Assumption 2.1. The key is invertibility of $𝑸 _ {X X}$. Otherwise, there is no unique solution to the equation

$$
    𝑸 _ {X X} \beta=𝑸 _ {X Y} . \qquad (2.29)
$$

When $𝑸 _ {X X}$ is not invertible there are multiple solutions to (2.29). In this case the coefficient $\beta$ is **not identified** as it does not have a unique value.

**Note (printed slip).** The box says “Theorem 2.5 shows that the linear projection coefficient β is identified (uniquely determined) under Assumption 2.1”. Theorem 2.5 is the finite regression variance result; existence and uniqueness of β under Assumption 2.1 is part 2 of Theorem 2.9. Read Theorem 2.9.

**Note (addendum).** Mathematical completion ($ℙ$-almost-sure vs identical non-degeneracy and singular solution manifold): Complementing the printed-slip note (`Theorem 2.9` for `Theorem 2.5`), refine the proof's statement that $𝑸 _ {XX} \gt 0$ "means that there is no non-zero vector $\alpha$ such that $\alpha^{\prime}X = 0$ identically": in measure-theoretic probability, $\alpha^{\prime}𝑸 _ {XX}\alpha = 𝔼[(\alpha^{\prime}X)^{2}] \gt 0$ for all $\alpha \in ℝ^{k} \setminus \lbrace0\rbrace$ is equivalent to requiring that no $\alpha \in ℝ^{k} \setminus \lbrace0\rbrace$ satisfies $\alpha^{\prime}X = 0$ $ℙ$*-almost surely* (`hansen_2022_probabilitystatistics :: Result (2.16 variance and degeneracy)`), which is strictly stronger than ruling out $\alpha^{\prime}X(\omega) = 0$ identically for all $\omega \in \Omega$! Counterexample: on $(ℝ, ℬ(ℝ), \mathrm{N}(0, 1))$, let $X _ {1}(\omega) = \omega$, $X _ {2}(\omega) = \omega + \mathbb{1}\lbrace\omega = 0\rbrace$, and $\alpha = (1, -1)^{\prime}$; then $\alpha^{\prime}X(0) = -1 \ne 0$ so $\alpha^{\prime}X$ is not identically zero, yet $ℙ[\alpha^{\prime}X = 0] = 1$, making $\alpha^{\prime}𝑸 _ {XX}\alpha = 0$ and $𝑸 _ {XX} = \bigl[\substack{1\cr 1}\mkern4mu \substack{1\cr 1}\bigr]$ singular. Algebraically, $𝑸 _ {XX} \gt 0$ implies invertibility because $𝑸 _ {XX}\alpha = 0 \implies \alpha^{\prime}𝑸 _ {XX}\alpha = 0 \implies \alpha = 0$, so $\ker(𝑸 _ {XX}) = \lbrace0\rbrace$ (`Definition (A.6 matrix rank nonsingularity and inverse)`). Conversely, when $𝑸 _ {XX} \ge 0$ is singular ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {XX}) \lt k$, under $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$), $𝑸 _ {XY} \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {XX})$ ensures (2.29) still has infinitely many solutions $𝑸 _ {XX}^{-}𝑸 _ {XY} + \ker(𝑸 _ {XX})$, so $\beta$ is not point-identified (though linear contrasts $c^{\prime}\beta$ with $c \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {XX})$ and the predictor $X^{\prime}\beta$ remain identified).

**Note.** The remainder of the box relates the quadratic form of the design matrix to uniqueness in the normal equations. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1113-1115; proof lines 1117-1131; manuscript p. 37.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L336-L346). Also: [`result_2_18_invertibility_identification_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L861-L948), [`result_2_18_invertibility_identification_minimizer_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L950-L992)

---

### Result (2.18 minimization of a quadratic function)

**Depends on:** Theorem A.6

**Regime.** Deterministic quadratic function of a vector with positive definite matrix C.

**Delivers.** Unique minimizer of a positive definite quadratic function.

**Statement.**
**Minimization**

The mean squared prediction error (2.19) is a function with vector argument of the form

$$
    f(x)=a-2 b^{\prime} x+x^{\prime} 𝑪 x
$$

where $𝑪\gt0$. For any function of this form, the unique minimizer is

$$
    x=𝑪^{-1} b . \qquad (2.30)
$$

**Referenced equations:**

$$
    S(\beta)=𝔼\left[Y^{2}\right]-2 \beta^{\prime} 𝔼[X Y]+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta . \qquad (2.19)
$$

**Proof.**
To see that this is the unique minimizer we present two proofs. The first uses matrix calculus. From Appendix A.20

$$
    \begin{aligned}
    \frac{\partial}{\partial x}\left(b^{\prime} x\right) & =b  \qquad (2.31)
    \end{aligned}
$$

$$
    \begin{aligned}
    \frac{\partial}{\partial x}\left(x^{\prime} 𝑪 x\right) & =2 𝑪 x  \qquad (2.32)
    \end{aligned}
$$

$$
    \begin{aligned}
    \frac{\partial^{2}}{\partial x \partial x^{\prime}}\left(x^{\prime} 𝑪 x\right) & =2 𝑪 . \qquad (2.33)
    \end{aligned}
$$

Using (2.31) and (2.32), we find

$$
    \frac{\partial}{\partial x} f(x)=-2 b+2 𝑪 x .
$$

The first-order condition for minimization sets this derivative equal to zero. Thus the solution satisfies $-2 b+2 𝑪 x=0$. Solving for $x$ we find (2.30). Using (2.33) we also find

$$
    \frac{\partial^{2}}{\partial x \partial x^{\prime}} f(x)=2 𝑪\gt0
$$

which is the second-order condition for minimization. This shows that (2.30) is the unique minimizer of $f(x)$.

Our second proof is algebraic. Re-write $f(x)$ as

$$
    f(x)=\left(a-b^{\prime} 𝑪^{-1} b\right)+\left(x-𝑪^{-1} b\right)^{\prime} 𝑪\left(x-𝑪^{-1} b\right) .
$$

The first term does not depend on $x$ so does not affect the minimizer. The second term is a quadratic form in a positive definite matrix. This means that for any non-zero $\alpha, \alpha^{\prime} 𝑪 \alpha\gt0$. Thus for $x \neq 𝑪^{-1} b$, the second-term is strictly positive, yet for $x=𝑪^{-1} b$ this term equals zero. It is therefore minimized at $x=𝑪^{-1} b$ as claimed.

**Note (addendum).** Mathematical completion (implicit symmetry hypothesis $𝑪^{\prime} = 𝑪$ and counterexample): Both printed proofs implicitly assume $𝑪 \in ℝ^{k \times k}$ is *symmetric* ($𝑪^{\prime} = 𝑪$), which holds automatically in Section 2.18 for $𝑪 = 𝑸 _ {XX} = 𝔼[XX^{\prime}]$ since $(XX^{\prime})^{\prime} = XX^{\prime}$, but is indispensable for general matrices satisfying $x^{\prime}𝑪x \gt 0$ ($x \ne 0$; Magnus and Neudecker (2019, Chapter 10)). Without $𝑪^{\prime} = 𝑪$, the true gradient and Hessian are $\frac{\partial}{\partial x}(x^{\prime}𝑪x) = (𝑪 + 𝑪^{\prime})x \ne 2𝑪x$ and $\frac{\partial^{2}}{\partial x\partial x^{\prime}}(x^{\prime}𝑪x) = 𝑪 + 𝑪^{\prime} \ne 2𝑪$, and expanding $(x - 𝑪^{-1}b)^{\prime}𝑪(x - 𝑪^{-1}b)$ produces cross-term $-b^{\prime}x - b^{\prime}(𝑪^{-1})^{\prime}𝑪x \ne -2b^{\prime}x$! Counterexample: for $k = 2$, $𝑪 = \bigl[\substack{1\cr -1}\mkern4mu \substack{1\cr 1}\bigr]$ satisfies $\alpha^{\prime}𝑪\alpha = \alpha _ {1}^{2} + \alpha _ {2}^{2} \gt 0$ for all ${\alpha \ne 0}$, yet for $a = 0$ and $b = (1, 0)^{\prime}$, $f(x) = -2x _ {1} + x _ {1}^{2} + x _ {2}^{2} = (x _ {1} - 1)^{2} + x _ {2}^{2} - 1$ has unique minimizer $x^{\ast} = (1, 0)^{\prime} = \bigl(\frac{𝑪 + 𝑪^{\prime}}{2}\bigr)^{-1}b$, whereas $𝑪^{-1}b = (\frac{1}{2}, \frac{1}{2})^{\prime} \ne x^{\ast}$ gives $f(𝑪^{-1}b) = -\frac{1}{2} \gt -1 = f(x^{\ast})$. When $𝑪^{\prime} = 𝑪$ and $𝑪 \gt 0$, $(𝑪^{-1})^{\prime} = 𝑪^{-1}$ makes both proofs exact and yields $\min _ {x \in ℝ^{k}} f(x) = a - b^{\prime}𝑪^{-1}b$.

**Note.** The titled box gives a matrix-calculus proof and then a proof by completing the square. The derivative identities are attributed to Appendix A.20. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1133-1145; proof lines 1147-1187; manuscript p. 38.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L160-L195)

---

### Result (2.20 linear predictor error variance)

**Depends on:** Definition (2.18 projection error), Theorem 2.9

**Regime.** Population linear projection with second moments and invertible regressor moment matrix, inherited: Assumption 2.1.

**Delivers.** Error variance expressed in terms of the joint second moments.

**Statement.**
One useful feature of this formula is that it shows that $Q _ {Y Y \cdot X}=Q _ {Y Y}-𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y}$ equals the variance of the error from the linear projection of $Y$ on $X$.

**Proof.**
As in the CEF model, we define the error variance as $\sigma^{2}=𝔼\left[e^{2}\right]$. Setting $Q _ {Y Y}=𝔼\left[Y^{2}\right]$ and $𝑸 _ {Y X}=$ $𝔼\left[Y X^{\prime}\right]$ we can write $\sigma^{2}$ as

$$
    \begin{aligned}
    \sigma^{2} & =𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] \cr
    & =𝔼\left[Y^{2}\right]-2 𝔼\left[Y X^{\prime}\right] \beta+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta \cr
    & =Q _ {Y Y}-2 𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y}+𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & =Q _ {Y Y}-𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & \stackrel{\text { def }}{=} Q _ {Y Y \cdot X} . \qquad (2.36)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (intercept requirement for $\mathop{\mathrm{var}}\nolimits[e]$ vs $𝔼[e^{2}]$ and Schur-complement bounds): Under `Assumption 2.1`, $Q _ {YY \cdot X} = Q _ {YY} - 𝑸 _ {YX}𝑸 _ {XX}^{-1}𝑸 _ {XY} = 𝔼[e^{2}]$ is always the *uncentered second moment* (minimum mean squared prediction error) of $e = Y - X^{\prime}\beta$, whereas $\mathop{\mathrm{var}}\nolimits[e] = 𝔼[e^{2}] - (𝔼[e])^{2}$; hence $Q _ {YY \cdot X}$ equals the *variance* $\mathop{\mathrm{var}}\nolimits[e]$ if and only if $𝔼[e] = 0$ (which holds whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {1}, \ldots, X _ {k})$ as in `Theorem 2.9` part 5, or whenever $𝔼[Y] = 𝔼[X]^{\prime}\beta$). Counterexample without a constant: for $X \sim \mathrm{Uniform}(0, 1)$ ($k = 1$) and $Y \equiv 1$, $Q _ {YY \cdot X} = 1 - \frac{(1/2)^{2}}{1/3} = \frac{1}{4} = 𝔼[e^{2}]$, whereas $e = 1 - \frac{3}{2}X$ has $𝔼[e] = \frac{1}{4} \ne 0$ and $\mathop{\mathrm{var}}\nolimits[e] = \frac{1}{4} - \frac{1}{16} = \frac{3}{16} \lt Q _ {YY \cdot X}$. Matrix-algebraically, $Q _ {YY \cdot X}$ is the Schur complement of $𝑸 _ {XX} \gt 0$ in the $(k + 1) \times (k + 1)$ PSD Gram matrix $𝔼\bigl[\binom{Y}{X}\binom{Y}{X}^{\prime}\bigr] = \bigl[\substack{Q _ {YY}\cr 𝑸 _ {XY}}\mkern4mu \substack{𝑸 _ {YX}\cr 𝑸 _ {XX}}\bigr] \ge 0$, satisfying $0 \le Q _ {YY \cdot X} \le Q _ {YY}$ (`Result (Matrix Cauchy-Schwarz Inequality B.33)`) with $Q _ {YY \cdot X} = 0 \iff Y = X^{\prime}\beta$ $ℙ$-almost surely.

**Note.** The display in Section 2.20 expands the mean squared error and substitutes the linear projection coefficient. Section 2.20 Linear Predictor Error Variance. Source passage: Ch_02/Ch_02.md, lines 1261-1261; proof lines 1249-1259; manuscript p. 40.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L348-L372). Also: [`result_2_20_linear_predictor_error_variance_eq_zero_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1033-L1056)

---

### Definition (2.21 covariance matrix)

**Depends on:** none

**Statement.**
${ }^{10}$ The **covariance matrix** between vectors $X$ and $Z$ is $\mathop{\mathrm{cov}}\nolimits(X, Z)=𝔼\left[(X-𝔼[X])(Z-𝔼[Z])^{\prime}\right]$. The covariance matrix of the vector $X$ is var $[X]=\mathop{\mathrm{cov}}\nolimits(X, X)=𝔼\left[(X-𝔼[X])(X-𝔼[X])^{\prime}\right]$.

**Note (addendum).** Mathematical completion: For measurable random vectors $X \in ℝ^{k _ {1}}$ and $Z \in ℝ^{k _ {2}}$, all $k _ {1}k _ {2}$ entries of $\mathop{\mathrm{cov}}\nolimits(X, Z) \in ℝ^{k _ {1} \times k _ {2}}$ exist and are finite whenever $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert Z\Vert^{2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`), satisfying $\mathop{\mathrm{cov}}\nolimits(X, Z) = 𝔼[XZ^{\prime}] - 𝔼[X]𝔼[Z]^{\prime}$ and $\mathop{\mathrm{cov}}\nolimits(Z, X) = \mathop{\mathrm{cov}}\nolimits(X, Z)^{\prime}$, while $\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{cov}}\nolimits(X, X) \in ℝ^{k _ {1} \times k _ {1}}$ is symmetric positive semidefinite (`hansen_2022_probabilitystatistics :: Theorem 4.21`).

**Note.** This definition is footnote 10 to the centered projection calculation in Section 2.21, on manuscript folio 41. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2174-2174; manuscript p. 41.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 2.10

**Depends on:** Definition (2.21 covariance matrix), Theorem 2.9, Definition (2.18 linear projection model)

**Regime.** Population linear projection with a separate intercept and nonsingular regressor covariance, inherited: Assumption 2.1.

**Delivers.** Intercept from the means and slope vector from the covariance matrix and cross-covariance.

**Statement.**
**Theorem 2.10** In the linear projection model $Y=X^{\prime} \beta+\alpha+e$,

$$
    \alpha=\mu _ {Y}-\mu _ {X}^{\prime} \beta \qquad (2.39)
$$

and

$$
    \beta=\mathop{\mathrm{var}}\nolimits[X]^{-1} \mathop{\mathrm{cov}}\nolimits(X, Y) . \qquad (2.40)
$$

**Referenced equations:**

$$
    𝔼[e]=0 . \qquad (2.28)
$$

**Proof.**
Sometimes it is useful to separate the constant from the other regressors and write the linear projection equation in the format

$$
    Y=X^{\prime} \beta+\alpha+e \qquad (2.37)
$$

where $\alpha$ is the intercept and $X$ does not contain a constant.

Taking expectations of this equation, we find

$$
    𝔼[Y]=𝔼\left[X^{\prime} \beta\right]+𝔼[\alpha]+𝔼[e]
$$

or $\mu _ {Y}=\mu _ {X}^{\prime} \beta+\alpha$ where $\mu _ {Y}=𝔼[Y]$ and $\mu _ {X}=𝔼[X]$, since $𝔼[e]=0$ from (2.28). (While $X$ does not contain a constant, the equation does so (2.28) still applies.) Rearranging, we find $\alpha=\mu _ {Y}-\mu _ {X}^{\prime} \beta$. Subtracting this equation from (2.37) we find

$$
    Y-\mu _ {Y}=\left(X-\mu _ {X}\right)^{\prime} \beta+e, \qquad (2.38)
$$

a linear equation between the centered variables $Y-\mu _ {Y}$ and $X-\mu _ {X}$. (They are centered at their means so are mean-zero random variables.) Because $X-\mu _ {X}$ is uncorrelated with $e$, (2.38) is also a linear projection. Thus by the formula for the linear projection model,

$$
    \begin{aligned}
    \beta & =\left(𝔼\left[\left(X-\mu _ {X}\right)\left(X-\mu _ {X}\right)^{\prime}\right]\right)^{-1} 𝔼\left[\left(X-\mu _ {X}\right)\left(Y-\mu _ {Y}\right)\right] \cr
    & =\mathop{\mathrm{var}}\nolimits[X]^{-1} \mathop{\mathrm{cov}}\nolimits(X, Y)
    \end{aligned}
$$

a function only of the covariances ${ }^{10}$ of $X$ and $Y$.

**Note (addendum).** Mathematical completion (Schur-complement equivalence of `Assumption 2.1` and centered-projection rigor): In (2.37), $X \in ℝ^{k}$ denotes the non-constant covariates and the full regressor vector is $\tilde{X} := (X^{\prime}, 1)^{\prime} \in ℝ^{k+1}$. Verify that `Assumption 2.1` holds for $(Y, \tilde{X})$ if and only if $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$ (since $𝔼\Vert\tilde{X}\Vert^{2} = 𝔼\Vert X\Vert^{2} + 1$), and $\mathop{\mathrm{var}}\nolimits[X] \gt 0$: partitioning $𝑸 _ {\tilde{X}\tilde{X}} = \bigl[\substack{𝔼[XX^{\prime}]\cr \mu _ {X}^{\prime}}\mkern4mu \substack{\mu _ {X}\cr 1}\bigr]$, its block UDL congruence factorization (`Result (A.6 partitioned matrix inverse)`; Horn and Johnson (2012, Theorem 7.7.7)) is $𝑸 _ {\tilde{X}\tilde{X}} = \bigl[\substack{𝑰 _ {k}\cr 𝟎}\mkern4mu \substack{\mu _ {X}\cr 1}\bigr]\bigl[\substack{\mathop{\mathrm{var}}\nolimits[X]\cr 𝟎}\mkern4mu \substack{𝟎\cr 1}\bigr]\bigl[\substack{𝑰 _ {k}\cr \mu _ {X}^{\prime}}\mkern4mu \substack{𝟎\cr 1}\bigr]$ because the Schur complement of $[1] \gt 0$ is $𝔼[XX^{\prime}] - \mu _ {X}\mu _ {X}^{\prime} = \mathop{\mathrm{var}}\nolimits[X]$! Hence $𝑸 _ {\tilde{X}\tilde{X}} \gt 0 \iff \mathop{\mathrm{var}}\nolimits[X] \gt 0$ (no non-zero $c \in ℝ^{k}$ makes $c^{\prime}X$ $ℙ$-almost surely constant; `hansen_2022_probabilitystatistics :: Theorem 4.21`). In the proof, $𝔼[\tilde{X}e] = 0$ gives both $𝔼[X e] = 0$ and $𝔼[e] = 0$, whence $𝔼[(X - \mu _ {X})e] = 𝔼[Xe] - \mu _ {X}𝔼[e] = 0$; multiplying $Y - \mu _ {Y} = (X - \mu _ {X})^{\prime}\beta + e$ on the left by $X - \mu _ {X}$, taking expectations, and inverting $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ yields $\beta = \mathop{\mathrm{var}}\nolimits[X]^{-1}\mathop{\mathrm{cov}}\nolimits(X, Y)$ directly (that is, the projection formula applies to the centered regressor because $X - \mu _ {X}$ itself satisfies `Assumption 2.1` on $ℝ^{k}$ with $𝔼[(X - \mu _ {X})(X - \mu _ {X})^{\prime}] = \mathop{\mathrm{var}}\nolimits[X] \gt 0$).

**Note.** The paragraphs before the theorem take expectations, center the variables, and apply the projection formula. Section 2.21 Regression Coefficients. Source passage: Ch_02/Ch_02.md, lines 1296-1306; proof lines 1265-1294; manuscript p. 41.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L376-L533)

---

### Definition (2.22 partitioned linear projection)

**Depends on:** Definition (2.18 linear projection model)

**Statement.**
Let the regressors be partitioned as

$$
    X=\binom{X _ {1}}{X _ {2}} . \qquad (2.41)
$$

We can write the projection of $Y$ on $X$ as

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

In this section we derive formulae for the sub-vectors $\beta _ {1}$ and $\beta _ {2}$.

Partition $𝑸 _ {X X}$ conformably with $X$

$$
    𝑸 _ {X X}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right]=\left[\begin{array}{ll}
    𝔼\left[X _ {1} X _ {1}^{\prime}\right] & 𝔼\left[X _ {1} X _ {2}^{\prime}\right] \cr
    𝔼\left[X _ {2} X _ {1}^{\prime}\right] & 𝔼\left[X _ {2} X _ {2}^{\prime}\right]
    \end{array}\right]
$$

and similarly

$$
    𝑸 _ {X Y}=\left[\begin{array}{l}
    𝑸 _ {1 Y} \cr
    𝑸 _ {2 Y}
    \end{array}\right]=\left[\begin{array}{l}
    𝔼\left[X _ {1} Y\right] \cr
    𝔼\left[X _ {2} Y\right]
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: For $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime} \in ℝ^{k}$ with $X _ {1} \in ℝ^{k _ {1}}$ and $X _ {2} \in ℝ^{k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$, $k _ {1} + k _ {2} = k$), conformal block dimensions are $\beta _ {1}, 𝑸 _ {1Y} \in ℝ^{k _ {1}}$, $\beta _ {2}, 𝑸 _ {2Y} \in ℝ^{k _ {2}}$, $𝑸 _ {11} \in ℝ^{k _ {1} \times k _ {1}}$, $𝑸 _ {22} \in ℝ^{k _ {2} \times k _ {2}}$, and $𝑸 _ {12} = 𝑸 _ {21}^{\prime} \in ℝ^{k _ {1} \times k _ {2}}$, and $𝔼[X e] = 0$ splits into the coupled normal equations $𝑸 _ {11}\beta _ {1} + 𝑸 _ {12}\beta _ {2} = 𝑸 _ {1Y}$ and $𝑸 _ {21}\beta _ {1} + 𝑸 _ {22}\beta _ {2} = 𝑸 _ {2Y}$.

**Note.** Section 2.22 Regression Sub-Vectors. Source passage: Ch_02/Ch_02.md, lines 1310-1350; manuscript p. 41.

---

### Result (2.22 regression coefficient sub-vectors)

**Depends on:** Definition (2.22 partitioned linear projection), Theorem 2.9

**Regime.** Population linear projection with a partitioned regressor vector, inherited: Assumption 2.1.

**Delivers.** Formulas for the two coefficient sub-vectors using blocks of the moment matrix.

**Statement.**
We have shown that $\beta _ {1}=𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {1 Y \cdot 2}$ and $\beta _ {2}=𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {2 Y \cdot 1}$.

**Referenced equations:**

$$
    \left[\begin{array}{ll}
    𝑨 _ {11} & 𝑨 _ {12} \cr
    𝑨 _ {21} & 𝑨 _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
    𝑨^{11} & 𝑨^{12} \cr
    𝑨^{21} & 𝑨^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    𝑨 _ {11 \cdot 2}^{-1} & -𝑨 _ {11 \cdot 2}^{-1} 𝑨 _ {12} 𝑨 _ {22}^{-1} \cr
    -𝑨 _ {22 \cdot 1}^{-1} 𝑨 _ {21} 𝑨 _ {11}^{-1} & 𝑨 _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (\text{A.3})
$$

**Proof.**
By the partitioned matrix inversion formula (A.3)

$$
    𝑸 _ {X X}^{-1}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
    𝑸^{11} & 𝑸^{12} \cr
    𝑸^{21} & 𝑸^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (2.43)
$$

where $𝑸 _ {11 \cdot 2} \stackrel{\text { def }}{=} 𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$ and $𝑸 _ {22 \cdot 1} \stackrel{\text { def }}{=} 𝑸 _ {22}-𝑸 _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {12}$. Thus

$$
    \begin{aligned}
    \beta & =\binom{\beta _ {1}}{\beta _ {2}} \cr
    & =\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right]\left[\begin{array}{c}
    𝑸 _ {1 Y} \cr
    𝑸 _ {2 Y}
    \end{array}\right] \cr
    & =\binom{𝑸 _ {11 \cdot 2}^{-1}\left(𝑸 _ {1 y}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {2 Y}\right)}{𝑸 _ {22 \cdot 1}^{-1}\left(𝑸 _ {2 y}-𝑸 _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {1 Y}\right)} \cr
    & =\binom{𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {1 Y \cdot 2}}{𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {2 Y \cdot 1}} .
    \end{aligned}
$$

**Note (printed slip).** In the third row of the display for β the leading terms are printed with a lower-case subscript, Q\_{1y} and Q\_{2y}. Read Q\_{1Y} and Q\_{2Y}, as in the rows above and below.

**Note (addendum).** Mathematical completion (automatic positive definiteness of principal blocks and Schur complements): Complementing the printed-slip note ($𝑸 _ {1Y}$ and $𝑸 _ {2Y}$), verify that under `Assumption 2.1` ($𝑸 _ {XX} \gt 0$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼[Y^{2}] \lt \infty$), *all four* matrices $𝑸 _ {11} \in ℝ^{k _ {1} \times k _ {1}}$, $𝑸 _ {22} \in ℝ^{k _ {2} \times k _ {2}}$, $𝑸 _ {11 \cdot 2} = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21}$, and $𝑸 _ {22 \cdot 1} = 𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12}$ are symmetric strictly positive definite and hence nonsingular, legitimizing (2.43) via `Result (A.6 partitioned matrix inverse)` (Horn and Johnson (2012, Theorem 7.7.7)): for any $c _ {1} \in ℝ^{k _ {1}} \setminus \lbrace0\rbrace$, $(c _ {1}^{\prime}, 0^{\prime})𝑸 _ {XX}(c _ {1}^{\prime}, 0^{\prime})^{\prime} = c _ {1}^{\prime}𝑸 _ {11}c _ {1} \gt 0$, so $𝑸 _ {11} \gt 0$, and symmetrically $𝑸 _ {22} \gt 0$; next, for any $c _ {1} \in ℝ^{k _ {1}} \setminus \lbrace0\rbrace$, setting $c _ {2} := -𝑸 _ {22}^{-1}𝑸 _ {21}c _ {1}$ gives $(c _ {1}^{\prime}, c _ {2}^{\prime})^{\prime} \ne 0$ and $0 \lt (c _ {1}^{\prime}, c _ {2}^{\prime})𝑸 _ {XX}(c _ {1}^{\prime}, c _ {2}^{\prime})^{\prime} = c _ {1}^{\prime}(𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21})c _ {1} = c _ {1}^{\prime}𝑸 _ {11 \cdot 2}c _ {1}$, proving $𝑸 _ {11 \cdot 2} \gt 0$ (and symmetrically $𝑸 _ {22 \cdot 1} \gt 0$). Also record explicitly the partial cross-moment definitions introduced implicitly in the last line: $𝑸 _ {1Y \cdot 2} := 𝑸 _ {1Y} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {2Y} \in ℝ^{k _ {1}}$ and $𝑸 _ {2Y \cdot 1} := 𝑸 _ {2Y} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {1Y} \in ℝ^{k _ {2}}$.

**Note.** Section 2.22 applies the partitioned inverse and multiplies by the partitioned cross-moment vector. Section 2.22 defines the partial cross-moments in the last two rows of the displayed matrix multiplication. Section 2.22 Regression Sub-Vectors. Source passage: Ch_02/Ch_02.md, lines 1382-1382; proof lines 1352-1381; manuscript p. 42.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L638-L707). Also: [`result_2_22_regression_coefficient_sub_vectors_blpCoef`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1079-L1110)

---

### Result (2.23 coefficient decomposition)

**Depends on:** Result (2.22 regression coefficient sub-vectors), Result (2.20 linear predictor error variance), Theorem 2.9

**Regime.** Population linear projection with one scalar regressor singled out, inherited: Assumption 2.1.

**Delivers.** The partial slope equals the simple projection coefficient on the residualized regressor.

**Statement.**
What this means is that in the multivariate projection equation (2.44), the coefficient $\beta _ {1}$ equals the projection coefficient from a regression of $Y$ on $u _ {1}$, the error from a projection of $X _ {1}$ on the other regressors $X _ {2}$. The error $u _ {1}$ can be thought of as the component of $X _ {1}$ which is not linearly explained by the other regressors. Thus the coefficient $\beta _ {1}$ equals the linear effect of $X _ {1}$ on $Y$ after stripping out the effects of the other variables.

There was nothing special in the choice of the variable $X _ {1}$. This derivation applies symmetrically to all coefficients in a linear projection. Each coefficient equals the simple regression of $Y$ on the error from a projection of that regressor on all the other regressors. Each coefficient equals the linear effect of that variable on $Y$ after linearly controlling for all the other regressors.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (2.22)
$$

$$
    \begin{aligned}
    \sigma^{2} & =𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] \cr
    & =𝔼\left[Y^{2}\right]-2 𝔼\left[Y X^{\prime}\right] \beta+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta \cr
    & =Q _ {Y Y}-2 𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y}+𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & =Q _ {Y Y}-𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & \stackrel{\text { def }}{=} Q _ {Y Y \cdot X} . \qquad (2.36)
    \end{aligned}
$$

**Proof.**
Take equation (2.42) for the case $\mathop{\mathrm{dim}}\nolimits\left(X _ {1}\right)=1$ so that $\beta _ {1} \in ℝ$.

$$
    Y=X _ {1} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (2.44)
$$

Now consider the projection of $X _ {1}$ on $X _ {2}$ :

$$
    \begin{aligned}
    X _ {1} & =X _ {2}^{\prime} \gamma _ {2}+u _ {1} \cr
    𝔼\left[X _ {2} u _ {1}\right] & =0 .
    \end{aligned}
$$

From (2.22) and (2.36), $\gamma _ {2}=𝑸 _ {22}^{-1} 𝑸 _ {21}$ and $𝔼\left[u _ {1}^{2}\right]=𝑸 _ {11 \cdot 2}=𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$. We can also calculate that

$$
    𝔼\left[u _ {1} Y\right]=𝔼\left[\left(X _ {1}-\gamma _ {2}^{\prime} X _ {2}\right) Y\right]=𝔼\left[X _ {1} Y\right]-\gamma _ {2}^{\prime} 𝔼\left[X _ {2} Y\right]=𝑸 _ {1 Y}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {2 Y}=𝑸 _ {1 Y \cdot 2} .
$$

We have found that

$$
    \beta _ {1}=𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {1 Y \cdot 2}=\frac{𝔼\left[u _ {1} Y\right]}{𝔼\left[u _ {1}^{2}\right]}
$$

the coefficient from the simple regression of $Y$ on $u _ {1}$.

**Note (addendum).** Mathematical completion (general multivariate population Frisch–Waugh–Lovell theorem and residual invariance): Under `Assumption 2.1`, extend the scalar derivation ($\mathop{\mathrm{dim}}\nolimits(X _ {1}) = 1$, where $𝔼[u _ {1}^{2}] = Q _ {11 \cdot 2} \gt 0$ guarantees a non-zero denominator in $\beta _ {1} = 𝔼[u _ {1}Y]/𝔼[u _ {1}^{2}]$) to arbitrary subvector dimensions $k _ {1} = \mathop{\mathrm{dim}}\nolimits(X _ {1}) \ge 1$ and $k _ {2} = \mathop{\mathrm{dim}}\nolimits(X _ {2}) \ge 1$, covering both single and double residualization (Frisch and Waugh (1933); Lovell (1963)). Define the matrix linear projection of $X _ {1}$ on $X _ {2}$ by $\boldsymbol{\Gamma} _ {21} := 𝑸 _ {22}^{-1}𝑸 _ {21} \in ℝ^{k _ {2} \times k _ {1}}$ with residual vector $U _ {1} := X _ {1} - \boldsymbol{\Gamma} _ {21}^{\prime}X _ {2} \in ℝ^{k _ {1}}$, and define the projection residual of $Y$ on $X _ {2}$ by $\tilde{Y} := Y - X _ {2}^{\prime}𝑸 _ {22}^{-1}𝑸 _ {2Y}$. Because $𝔼[X _ {2}U _ {1}^{\prime}] = 𝑸 _ {21} - 𝑸 _ {22}𝑸 _ {22}^{-1}𝑸 _ {21} = 𝟎$, we have $𝔼[U _ {1}U _ {1}^{\prime}] = 𝔼[U _ {1}X _ {1}^{\prime}] = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} = 𝑸 _ {11 \cdot 2} \gt 0$ (`Result (2.22 regression coefficient sub-vectors)`) and $𝔼[U _ {1}\tilde{Y}] = 𝔼[U _ {1}Y] - 𝔼[U _ {1}X _ {2}^{\prime}]𝑸 _ {22}^{-1}𝑸 _ {2Y} = 𝔼[U _ {1}Y] = 𝑸 _ {1Y} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {2Y} = 𝑸 _ {1Y \cdot 2}$. Therefore `Result (2.22 regression coefficient sub-vectors)` yields $\beta _ {1} = (𝔼[U _ {1}U _ {1}^{\prime}])^{-1}𝔼[U _ {1}Y] = (𝔼[U _ {1}U _ {1}^{\prime}])^{-1}𝔼[U _ {1}\tilde{Y}]$. Moreover, substituting $X _ {1} = \boldsymbol{\Gamma} _ {21}^{\prime}X _ {2} + U _ {1}$ into $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + e$ gives $Y = U _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}(\beta _ {2} + \boldsymbol{\Gamma} _ {21}\beta _ {1}) + e$; since $𝔼[X _ {2}U _ {1}^{\prime}] = 𝟎$ and $𝔼[X _ {2}e] = 0$, pre-multiplying by $𝑸 _ {22}^{-1}X _ {2}$ and taking expectations gives $𝑸 _ {22}^{-1}𝑸 _ {2Y} = \beta _ {2} + \boldsymbol{\Gamma} _ {21}\beta _ {1}$, whence $\tilde{Y} - U _ {1}^{\prime}\beta _ {1} = e$ $ℙ$-almost surely (double residualization recovers both $\beta _ {1}$ and the exact long-regression projection error $e$, whereas regressing unresidualized $Y$ on $U _ {1}$ recovers $\beta _ {1}$ with error $e + X _ {2}^{\prime}(\beta _ {2} + \boldsymbol{\Gamma} _ {21}\beta _ {1}){}$).

**Note.** Section 2.23 projects the scalar regressor on the others, then evaluates its residual variance and its cross-moment with the outcome. Section 2.23 Coefficient Decomposition. Source passage: Ch_02/Ch_02.md, lines 1417-1419; proof lines 1388-1415; manuscript p. 42.

**Note (references).** (1) Frisch, Ragnar and Frederick V. Waugh (1933): “Partial time regressions as compared with individual trends,” *Econometrica*, 1, 387-401. · [DOI 10.2307/1907330](https://doi.org/10.2307/1907330) (2) Lovell, Michael C. (1963): “Seasonal adjustment of economic time series,” *Journal of the American Statistical Association*, 58, 993-1010. · [DOI 10.1080/01621459.1963.10480682](https://doi.org/10.1080/01621459.1963.10480682)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L722-L859). Also: [`result_2_23_coefficient_decomposition_residual`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1112-L1181), [`result_2_23_coefficient_decomposition_double_residual`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1183-L1236)

---

### Definition (2.24 long and short regressions)

**Depends on:** Definition (2.22 partitioned linear projection)

**Statement.**
Again, let the regressors be partitioned as in (2.41). Consider the projection of $Y$ on $X _ {1}$ only. Perhaps this is done because the variables $X _ {2}$ are not observed. This is the equation

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \gamma _ {1}+u  \qquad (2.45)\cr
    𝔼\left[X _ {1} u\right] & =0 .
    \end{aligned}
$$

Notice that we have written the coefficient as $\gamma _ {1}$ rather than $\beta _ {1}$ and the error as $u$ rather than $e$. This is because (2.45) is different than (2.42). Goldberger (1991) introduced the catchy labels **long regression** for (2.42) and **short regression** for (2.45) to emphasize the distinction.

**Referenced equations:**

$$
    X=\binom{X _ {1}}{X _ {2}} . \qquad (2.41)
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Under `Assumption 2.1` for the long regression on $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime}$, $𝔼\Vert X _ {1}\Vert^{2} \le 𝔼\Vert X\Vert^{2} \lt \infty$ and $𝑸 _ {11} = 𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$ hold automatically (`Result (2.22 regression coefficient sub-vectors)`), guaranteeing without further assumptions that the short-regression coefficient $\gamma _ {1} = 𝑸 _ {11}^{-1}𝑸 _ {1Y} \in ℝ^{k _ {1}}$ and error $u = Y - X _ {1}^{\prime}\gamma _ {1}$ exist uniquely (`Theorem 2.9`).

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1423-1432; manuscript p. 43.

**Note (references).** (1) Goldberger, Arthur S. (1991): *A Course in Econometrics*, Harvard University Press. · [ISBN 0-674-17544-1](https://openlibrary.org/isbn/0674175441)

---

### Result (2.24 omitted variable bias)

**Depends on:** Definition (2.24 long and short regressions), Theorem 2.9

**Regime.** Nested population linear projections with second moments and invertible regressor moment matrices, inherited: Assumption 2.1.

**Delivers.** Difference between the coefficient vectors in the short and long projections.

**Statement.**
Observe that $\gamma _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2} \neq \beta _ {1}$ unless $\Gamma _ {12}=0$ or $\beta _ {2}=0$. Thus the short and long regressions have different coefficients. They are the same only under one of two conditions. First, if the projection of $X _ {2}$ on $X _ {1}$ yields a set of zero coefficients (they are uncorrelated), or second, if the coefficient on $X _ {2}$ in (2.42) is zero. The difference $\Gamma _ {12} \beta _ {2}$ between $\gamma _ {1}$ and $\beta _ {1}$ is known as **omitted variable bias**. It is the consequence of omission of a relevant correlated variable.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

**Proof.**
Typically, $\beta _ {1} \neq \gamma _ {1}$, except in special cases. To see this, we calculate

$$
    \begin{aligned}
    \gamma _ {1} & =\left(𝔼\left[X _ {1} X _ {1}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {1} Y\right] \cr
    & =\left(𝔼\left[X _ {1} X _ {1}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {1}\left(X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e\right)\right] \cr
    & =\beta _ {1}+\left(𝔼\left[X _ {1} X _ {1}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {1} X _ {2}^{\prime}\right] \beta _ {2} \cr
    & =\beta _ {1}+\Gamma _ {12} \beta _ {2}
    \end{aligned}
$$

where $\Gamma _ {12}=𝑸 _ {11}^{-1} 𝑸 _ {12}$ is the coefficient matrix from a projection of $X _ {2}$ on $X _ {1}$ where we use the notation from Section 2.22.

**Note (addendum).** The text says the short and long coefficients are the same “only under one of two conditions”, Γ₁₂ = 0 or β₂ = 0. Those conditions are sufficient, and they are necessary when X₂ is a single variable. When X₂ has several components the product Γ₁₂β₂ can be zero with both factors non-zero (the separate biases cancel), so in general γ₁ = β₁ exactly when Γ₁₂β₂ = 0.

**Note (addendum).** Mathematical completion (matrix dimensions, uncentered orthogonality vs zero covariance, and error-variance inflation): Complementing the addendum that $\gamma _ {1} = \beta _ {1} \iff \Gamma _ {12}\beta _ {2} = 0$, clarify three points under `Assumption 2.1` on $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + k _ {2}}$: (1) *Matrix orientation*: $\Gamma _ {12} = 𝑸 _ {11}^{-1}𝑸 _ {12} \in ℝ^{k _ {1} \times k _ {2}}$ has $\ell$-th column $𝑸 _ {11}^{-1}𝔼[X _ {1}X _ {2\ell}]$, so the vector linear projection of $X _ {2}$ on $X _ {1}$ is $𝒫[X _ {2} \mid X _ {1}] = \Gamma _ {12}^{\prime}X _ {1}$, and the third line of the proof uses $𝔼[X _ {1}e] = 0$ (the first $k _ {1}$ rows of $𝔼[X e] = 0$). (2) *Uncentered orthogonality vs zero covariance*: The text's parenthetical gloss "(they are uncorrelated)" for $\Gamma _ {12} = 0$ requires $X _ {1}$ to contain a constant! Algebraically, $\Gamma _ {12} = 𝟎 \iff 𝑸 _ {12} = 𝔼[X _ {1}X _ {2}^{\prime}] = 𝟎$ (uncentered orthogonality): if $X _ {1} = (\tilde{X} _ {1}^{\prime}, 1)^{\prime}$ includes a constant, applying `Theorem 2.10` shows the non-intercept slope subvectors satisfy $\tilde{\gamma} _ {1} = \tilde{\beta} _ {1} + \mathop{\mathrm{var}}\nolimits[\tilde{X} _ {1}]^{-1}\mathop{\mathrm{cov}}\nolimits(\tilde{X} _ {1}, X _ {2})\beta _ {2}$, so $\mathop{\mathrm{cov}}\nolimits(\tilde{X} _ {1}, X _ {2}) = 𝟎$ indeed makes $\tilde{\gamma} _ {1} = \tilde{\beta} _ {1}$ (shifting only the intercept by $𝔼[X _ {2}]^{\prime}\beta _ {2}$); if $X _ {1}$ does *not* include a constant, independent $X _ {1}, X _ {2}$ with $𝔼[X _ {1}] = 𝔼[X _ {2}] = 1$ and $\beta _ {2} = 1$ are uncorrelated ($\mathop{\mathrm{cov}}\nolimits(X _ {1}, X _ {2}) = 0$) yet have $𝔼[X _ {1}X _ {2}] = 1 \ne 0$ and $\gamma _ {1} - \beta _ {1} = 𝔼[X _ {1}^{2}]^{-1} \gt 0$. (3) *Induced short-regression error*: Substituting $\gamma _ {1} = \beta _ {1} + \Gamma _ {12}\beta _ {2}$ gives $u = e + (X _ {2} - \Gamma _ {12}^{\prime}X _ {1})^{\prime}\beta _ {2}$, with orthogonal second-moment decomposition $𝔼[u^{2}] = 𝔼[e^{2}] + \beta _ {2}^{\prime}𝑸 _ {22 \cdot 1}\beta _ {2} \ge 𝔼[e^{2}]$.

**Note.** Section 2.24 substitutes the long projection into the short projection formula. Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1447-1447; proof lines 1434-1445; manuscript p. 43.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1238-L1265). Also: [`result_2_24_omitted_variable_bias_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1267-L1280), [`result_2_24_omitted_variable_bias_iff_unique`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1282-L1313)

---

[Previous part](part_02.md) · [Next part](part_04.md)
