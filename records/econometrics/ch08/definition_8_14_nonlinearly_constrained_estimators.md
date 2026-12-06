[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.14 nonlinearly constrained estimators)

**Depends on:** Definition (8.14 nonlinear equality constraint), Definition (8.2 constrained least squares), Definition (8.5 minimum distance estimator)

**Statement.**
The constrained least squares and minimum distance estimators of $\beta$ subject to (8.44) solve the minimization problems

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{cls}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta)  \qquad (8.45)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{md}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) \qquad (8.46)
    \end{aligned}
$$

where $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J(\beta)$ are defined in (8.4) and (8.19), respectively. The solutions solve the Lagrangians

$$
    ℒ(\beta, \lambda)=\frac{1}{2} \mathop{\mathrm{SSE}}\nolimits(\beta)+\lambda^{\prime} r(\beta)
$$

or

$$
    ℒ(\beta, \lambda)=\frac{1}{2} J(\beta)+\lambda^{\prime} r(\beta) \qquad (8.47)
$$

over $(\beta, \lambda)$.

Computationally there is no general closed-form solution so they must be found numerically. Algorithms to numerically solve (8.45) and (8.46) are known as **constrained optimization** methods and are available in programming languages including MATLAB and R. See Chapter 12 of *Probability and Statistics for Economists*.

**Referenced equations:**

$$
    r(\beta)=0 \qquad (8.44)
$$

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}=𝒀^{\prime} 𝒀-2 𝒀^{\prime} 𝑿 \beta+\beta^{\prime} 𝑿^{\prime} 𝑿 \beta . \qquad (8.4)
$$

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) . \qquad (8.19)
$$

**Note (addendum).** Mathematical completion: Three analytical points govern (8.45)–(8.47): (1) *Existence and measurability without compactness*: Whenever $r : ℝ^{k} \to ℝ^{q}$ is continuous with $B := \lbrace\beta \in ℝ^{k} : r(\beta) = 0\rbrace \ne \emptyset$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($𝑿^{\prime}𝑿 \gt 0$), and $\widehat{𝑾} \gt 0$, both $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J(\beta)$ are continuous and coercive ($\mathop{\mathrm{SSE}}\nolimits(\beta), J(\beta) \to +\infty$ as $\Vert\beta\Vert \to \infty$), so intersecting $B$ with a closed sublevel ball $\lbrace\beta : J(\beta) \le J(b _ {0})\rbrace$ ($b _ {0} \in B$) reduces minimization to a nonempty compact set, guaranteeing global minimizers by Weierstrass's theorem (Magnus and Neudecker (2019, Theorem 7.1)) and Borel-measurable selectors by the Measurable Maximum Theorem (Jennrich (1969, Lemma 2)). (2) *Finite-sample non-uniqueness*: Because $B$ is generally nonconvex, global minimizers need not be unique in finite samples (for $\widehat{\beta} = (0, 0)^{\prime}$, $\widehat{𝑾} = 𝑰 _ {2}$, and $r(\beta) = \beta _ {1}\beta _ {2} - 1$, $J(\beta) = n(\beta _ {1}^{2} + \beta _ {2}^{2})$ attains its minimum ${2}n$ at both $(1, 1)^{\prime}$ and $(-1, -1)^{\prime}$). (3) *Constraint qualification for Lagrangians*: A local minimizer $\widetilde{\beta}$ of (8.46) satisfies $\frac{\partial ℒ}{\partial\beta} = -n\widehat{𝑾}(\widehat{\beta} - \widetilde{\beta}) + \frac{\partial}{\partial\beta}r(\widetilde{\beta})^{\prime}\lambda = 0$ only under a constraint qualification such as LICQ $\mathop{\mathrm{rank}}\nolimits(\frac{\partial}{\partial\beta}r(\widetilde{\beta})^{\prime}) = q$ (Magnus and Neudecker (2019, Theorem 7.10); `hansen_2022_probabilitystatistics :: Procedure (12.7 Lagrange multiplier method)`; without LICQ, minimizing $(\beta _ {1} - 1)^{2}$ subject to $r(\beta _ {1}) = \beta _ {1}^{3} = 0$ has unique minimizer $\widetilde{\beta} _ {1} = 0$ where $\frac{\partial ℒ}{\partial\beta _ {1}}(0, \lambda) = -2 \ne 0$ for all $\lambda$).

**Note.** Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 934-962; manuscript p. 215.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
