[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.10 plug-in derivative matrix)

**Depends on:** Definition (7.10 plug-in parameter transformation)

**Statement.**
For inference we need an estimator of the asymptotic covariance matrix $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$. For this it is typical to use the plug-in estimator

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime} . \qquad (7.27)
$$

The derivative in (7.27) may be calculated analytically or numerically. By analytically, we mean working out the formula for the derivative and replacing the unknowns by point estimates. For example, if $\theta=$ $\beta _ {j} / \beta _ {l}$ then $\frac{\partial}{\partial \beta} r(\beta)$ is (7.26).
However in some cases the function $r(\beta)$ may be extremely complicated and a formula for the analytic derivative may not be easily available. In this case numerical differentiation may be preferable.
Let $\delta _ {l}=(0 \cdots 1 \cdots 0)^{\prime}$ be the unit vector with the "1" in the $l^{t h}$ place. The $j l^{t h}$ element of a numerical derivative $\widehat{𝑹}$ is

$$
    \widehat{𝑹} _ {j l}=\frac{r _ {j}\left(\widehat{\beta}+\delta _ {l} \epsilon\right)-r _ {j}(\widehat{\beta})}{\epsilon}
$$

for some small $\epsilon$.

**Referenced equations:**

$$
    𝑹=\frac{\partial}{\partial \beta} r(\beta)=\left(\begin{array}{c}
    \frac{\partial}{\partial \beta _ {1}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {j}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {\ell}}\left(\beta _ {j} / \beta _ {l}\right) \cr
    \vdots \cr
    \frac{\partial}{\partial \beta _ {k}}\left(\beta _ {j} / \beta _ {l}\right)
    \end{array}\right)=\left(\begin{array}{c}
    0 \cr
    \vdots \cr
    1 / \beta _ {l} \cr
    \vdots \cr
    -\beta _ {j} / \beta _ {l}^{2} \cr
    \vdots \cr
    0
    \end{array}\right) \qquad (7.26)
$$

**Note (printed slip).** The numerical derivative is printed as R̂\_jl = [r_j(β̂ + δ_l ε) − r_j(β̂)]/ε and called the jl-th element of R̂. The quotient approximates the derivative of r_j with respect to β_l. Since R = (∂/∂β) r(β)′ is k × q, with rows indexed by the coefficients and columns by the components of r, this is the element of R̂ in row l and column j, not in row j and column l.

**Note (addendum).** Mathematical completion: For analytical differentiation in (7.27), $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widehat{\beta})'$ is well-defined on $\lbrace\widehat{\beta} \in U\rbrace$ where $U \ni \beta$ is the open differentiability domain of $r$. For the numerical forward-difference quotient (correcting the row/column index to $[\widehat{𝑹}^{(\epsilon)}] _ {\ell j} = \epsilon^{-1}[r _ {j}(\widehat{\beta} + \epsilon\delta _ {\ell}) - r _ {j}(\widehat{\beta})]$), a fixed nonzero $\epsilon$ converges in probability to the biased secant slope $\epsilon^{-1}[r _ {j}(\beta + \epsilon\delta _ {\ell}) - r _ {j}(\beta)] \ne \partial r _ {j}(\beta)/\partial\beta _ {\ell}$ whenever $r _ {j}$ is nonlinear; consistency $\widehat{𝑹}^{(\epsilon _ {n})} \xrightarrow{p} 𝑹$ requires $\epsilon = \epsilon _ {n} \to 0$ ($\epsilon _ {n} \ne 0$) as $n \to \infty$, under which the Mean Value Theorem on $\lbrace\widehat{\beta} \in B(\beta, \eta),\thinspace \vert\epsilon _ {n}\vert \lt \eta\rbrace \subseteq \lbrace\widehat{\beta}, \widehat{\beta} + \epsilon _ {n}\delta _ {\ell} \in U\rbrace$ gives $[\widehat{𝑹}^{(\epsilon _ {n})}] _ {\ell j} = \frac{\partial r _ {j}}{\partial\beta _ {\ell}}(\widehat{\beta} + \tau _ {n,\ell,j}\epsilon _ {n}\delta _ {\ell}) \xrightarrow{p} \frac{\partial r _ {j}}{\partial\beta _ {\ell}}(\beta)$ ($\tau _ {n,\ell,j} \in (0, 1){}$) by continuity of $D r$ at $\beta$ (with $O _ {p}(\vert\epsilon _ {n}\vert)$ bias when $r \in C^{2}(U)$, improved to $O _ {p}(\epsilon _ {n}^{2})$ by central differences).

**Note.** The quotient is the book’s forward difference with a small perturbation in one coordinate. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 711-725; manuscript p. 176.
