[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.8 dual constrained Lasso minimization)

**Depends on:** Definition (29.8 Lasso estimator)

**Regime.** Deterministic; 1-norm penalized and 1-norm constrained least squares problems.

**Delivers.** Equivalence of 1-norm constrained least squares and the penalized Lasso estimator.

**Statement.**
The Lasso minimization problem has the dual constrained minimization problem

$$
    \widehat{\beta} _ {\text {Lasso }}=\underset{\Vert\beta\Vert _ {1} \leq \tau}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits _ {1}(\beta) .
$$

**Proof.**
To see that the two problems are the same observe that the constrained minimization problem has the Lagrangian

$$
    \min _ {\beta}(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda\left(\sum _ {j=1}^{p}\left\vert\beta _ {j}\right\vert-\tau\right)
$$

which has first order conditions

$$
    -2 𝑿 _ {j}^{\prime}(𝒀-𝑿 \beta)+\lambda \mathop{\mathrm{sgn}}\nolimits\left(\beta _ {j}\right)=0 .
$$

This is the same as those for minimization of the penalized criterion. Thus the solutions are identical.

**Note (printed slip).** The constrained minimization display prints $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta)$, whereas $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ was defined to include the 1-norm penalty; as shown in the Lagrangian display below, the objective is the unpenalized sum of squared errors $(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)$.

**Note (addendum).** Mathematical completion (subdifferential KKT optimality and constrained duality): Because $\beta _ {j} \mapsto \vert\beta _ {j}\vert$ is nondifferentiable at $\beta _ {j} = 0$, the printed stationarity display $-2𝑿 _ {j}^{\prime}(𝒀 - 𝑿\beta) + \lambda\mathop{\mathrm{sgn}}\nolimits(\beta _ {j}) = 0$ must be formulated via the convex subdifferential $\partial\Vert\beta\Vert _ {1} = \lbrace s \in [-1, 1]^{p} : s _ {j} = \mathop{\mathrm{sgn}}\nolimits(\beta _ {j}) \text{ whenever } \beta _ {j} \ne 0\rbrace$ (Bühlmann and van de Geer (2011, Lemma 2.1); Wainwright (2019, Theorem 7.21) proof, eq. (7.48)): for ${\lambda \gt 0}$, $\widehat{\beta} \in ℝ^{p}$ minimizes $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ iff there exists $s \in \partial\Vert\widehat{\beta}\Vert _ {1}$ such that $-2𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) + \lambda s = 0$ (equivalently, $2𝑿 _ {j}^{\prime}(𝒀 - 𝑿\widehat{\beta}) = \lambda\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {j})$ if $\widehat{\beta} _ {j} \ne 0$ and $\vert2𝑿 _ {j}^{\prime}(𝒀 - 𝑿\widehat{\beta})\vert \le \lambda$ if $\widehat{\beta} _ {j} = 0$; in particular $\widehat{\beta} = 0$ is optimal iff $\Vert2𝑿^{\prime}𝒀\Vert _ {\infty} \le \lambda$, and dividing by $n$ gives the normalized KKT form $-\frac{1}{n}𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) + \widetilde{\lambda}s = 0$ with $\widetilde{\lambda} = \lambda/(2n){}$). For the dual $\ell _ {1}$-ball problem $\min _ {\Vert\beta\Vert _ {1} \le \tau} \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2}$ (${\tau \ge 0}$), let $\tau _ {\min}^{\mathrm{ols}} := \min\lbrace\Vert\beta\Vert _ {1} : 𝑿^{\prime}𝑿\beta = 𝑿^{\prime}𝒀\rbrace$. By KKT complementarity (Slater's condition holding for ${\tau \gt 0}$ at $\beta = 0$): for any ${\lambda \gt 0}$ and $\widehat{\beta} \in ℳ(\lambda)$, $\widehat{\beta}$ solves the constrained problem at $\tau = \Vert\widehat{\beta}\Vert _ {1}$; conversely, for $0 \lt \tau \lt \tau _ {\min}^{\mathrm{ols}}$ there exists ${\lambda \gt 0}$ such that the solution sets coincide with binding constraint $\Vert\widehat{\beta}\Vert _ {1} = \tau$ (while at $\tau = 0$ the unique solution is ${0}$, and for $\tau \ge \tau _ {\min}^{\mathrm{ols}}$ the KKT multiplier is $\lambda = 0$).

**Note.** The Lagrangian argument immediately follows the statement. Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 325-329; proof lines 331-343; manuscript p. 930.

**Note (references).** (1) Bühlmann, Peter and Sara van de Geer (2011): *Statistics for High-Dimensional Data: Methods, Theory and Applications*, Springer-Verlag. · [DOI 10.1007/978-3-642-20192-9](https://doi.org/10.1007/978-3-642-20192-9) (2) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/LassoAlgebra.lean#L17-L29)
