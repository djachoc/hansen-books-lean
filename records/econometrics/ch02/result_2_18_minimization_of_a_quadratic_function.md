[Econometrics: records](../README.md) / [`ch02`](README.md)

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
