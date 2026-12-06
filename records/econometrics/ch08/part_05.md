[Econometrics: records](../README.md) / [`ch08`](../ch08.md) / part 5 of 5

### Definition (8.13 local misspecification)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
An alternative approach to the asymptotic distribution theory under misspecification uses the concept of local alternatives. It is a technical device which might seem a bit artificial but it is a powerful method to derive useful distributional approximations in a wide variety of contexts. The idea is to index the true coefficient $\beta _ {n}$ by $n$ via the relationship

$$
    𝑹^{\prime} \beta _ {n}=𝒄+\delta n^{-1 / 2} . \qquad (8.41)
$$

for some $\delta \in ℝ^{q}$. Equation (8.41) specifies that $\beta _ {n}$ violates (8.1) and thus the constraint is misspecified. However, the constraint is "close" to correct as the difference $𝑹^{\prime} \beta _ {n}-𝒄=\delta n^{-1 / 2}$ is "small" in the sense that it decreases with the sample size $n$. We call (8.41) **local misspecification**.

The asymptotic theory is derived as $n \rightarrow \infty$ under the sequence of probability distributions with the coefficients $\beta _ {n}$. The way to think about this is that the true value of the parameter is $\beta _ {n}$ and it is "close" to satisfying (8.1). The reason why the deviation is proportional to $n^{-1 / 2}$ is because this is the only choice under which the localizing parameter $\delta$ appears in the asymptotic distribution but does not dominate it. The best way to see this is to work through the asymptotic approximation.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: In `StatLean` measure-theoretic terms, local misspecification specifies a triangular array of probability models $\lbrace ℙ _ {n}\rbrace _ {n \ge 1}$ under which row $n$ consists of observations $(Y _ {n i}, X _ {n i}) _ {i=1}^{n}$ satisfying $Y _ {ni} = X _ {ni}^{\prime}\beta _ {n} + e _ {ni}$, $𝔼 _ {n}[X _ {n i}e _ {n i}] = 0$, and $𝑹^{\prime}\beta _ {n} = 𝒄 + \delta n^{-1/2}$ ($\delta \in ℝ^{q}$ fixed, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, e.g. $\beta _ {n} = \beta _ {0} + 𝑹(𝑹^{\prime}𝑹)^{-1}\delta n^{-1/2} \to \beta _ {0}$). For a general Pitman drift $𝑹^{\prime}\beta _ {n} - 𝒄 = \delta n^{-\alpha}$ (${\delta \ne 0}$): if $\alpha \gt 1/2$, $\sqrt{n}(𝑹^{\prime}\beta _ {n} - 𝒄) \to 0$ so asymptotic bias vanishes at $\sqrt{n}$ scale; if $0 \le \alpha \lt 1/2$, $\Vert\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta _ {n})\Vert \asymp n^{1/2 - \alpha} \to \infty$ so bias dominates sampling noise; only $\alpha = 1/2$ yields a finite nonzero asymptotic bias alongside $O _ {p}(1)$ normal sampling variation.

**Note.** Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 873-881; manuscript p. 214.

---

### Result (8.13 minimum distance under local misspecification)

**Depends on:** Definition (8.13 local misspecification), Definition (8.5 minimum distance estimator), Assumption 8.2, Result (8.5 minimum distance solution)

**Regime.** Sequence of true coefficients with a fixed local displacement at the inverse square-root sample-size rate and the unrestricted normal limit (8.42). No additional moment condition is stated.

**Delivers.** A noncentral asymptotic normal law for the scaled minimum distance estimator centered at the true coefficient sequence.

**Statement.**
Consequently we find that the asymptotic distribution equals

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta _ {n}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)+𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} \delta=\mathrm{N}\left(\delta^{\ast}, 𝑽 _ {\beta}(𝑾)\right) \qquad (8.43)
$$

where $\delta^{\ast}=𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} \delta$.

**Referenced equations:**

$$
    𝑹^{\prime} \beta _ {n}=𝒄+\delta n^{-1 / 2} . \qquad (8.41)
$$

**Proof.**
Since $\beta _ {n}$ is the true coefficient value, then $Y=X^{\prime} \beta _ {n}+e$ and we have the standard representation for the unconstrained estimator, namely

$$
    \sqrt{n}\left(\widehat{\beta}-\beta _ {n}\right)=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right) . \qquad (8.42)
$$

There is no difference under fixed (classical) or local asymptotics since the right-hand-side is independent of the coefficient $\beta _ {n}$.

A difference arises for the constrained estimator. Using (8.41), $𝒄=𝑹^{\prime} \beta _ {n}-\delta n^{-1 / 2}$ so

$$
    𝑹^{\prime} \widehat{\beta}-𝒄=𝑹^{\prime}\left(\widehat{\beta}-\beta _ {n}\right)+\delta n^{-1 / 2}
$$

and

$$
    \begin{aligned}
    \widetilde{\beta} _ {\mathrm{md}} & =\widehat{\beta}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) \cr
    & =\widehat{\beta}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(\widehat{\beta}-\beta _ {n}\right)+\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} \delta n^{-1 / 2} .
    \end{aligned}
$$

It follows that

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta _ {n}\right)=\left(𝑰 _ {k}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta}-\beta _ {n}\right)+\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} \delta .
$$

The first term is asymptotically normal (from 8.42)). The second term converges in probability to a constant. This is because the $n^{-1 / 2}$ local scaling in (8.41) is exactly balanced by the $\sqrt{n}$ scaling of the estimator. No alternative rate would have produced this result.

**Note (printed slip).** From (8.41), $𝑹^{\prime}\widehat{\beta}-𝒄=𝑹^{\prime}(\widehat{\beta}-\beta _ {n})+\delta n^{-1/2}$; substituting this into the minimum distance formula gives $-\widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}\delta n^{-1/2}$ for the final term. The text prints a plus sign on that displacement and carries the plus sign into the next display, into (8.43), and into the definition of $\delta^{\ast}$; read the displacement and $\delta^{\ast}$ with a minus sign.

**Note (printed slip).** In (8.43) the first limit is printed as $\mathrm{N}(0,𝑽 _ {\beta})$; the term $(𝑰 _ {k}-𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime})\sqrt{n}(\widehat{\beta}-\beta _ {n})$ has asymptotic covariance $𝑽 _ {\beta}(𝑾)$, matching the right-hand side of (8.43).

**Note (addendum).** Mathematical completion: Rigorous derivation of (8.42)–(8.43) along the triangular array $\lbrace ℙ _ {n}\rbrace _ {n \ge 1}$ requires either: (a) a fixed i.i.d. law for $(X _ {i}, e _ {i})$ satisfying $𝔼\Vert X _ {1}\Vert^{4} \lt \infty$, $𝔼[e _ {1}^{4}] \lt \infty$, $𝔼[X _ {1}e _ {1}] = 0$, and $𝑸 _ {XX} = 𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$ with $Y _ {ni} := X _ {i}^{\prime}\beta _ {n} + e _ {i}$ (where $(n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime})^{-1}(n^{-1/2}\sum _ {i=1}^{n}X _ {i}e _ {i})$ is literally invariant to $\beta _ {n}$, so `Theorem 7.3` gives (8.42) directly), or (b) for general drifting laws $ℙ _ {n}$, rowwise i.i.d. sampling with $𝔼 _ {n}[X _ {n1}X _ {n1}^{\prime}] \to 𝑸 _ {XX} \gt 0$, $𝔼 _ {n}[X _ {n1}X _ {n1}^{\prime}e _ {n1}^{2}] \to \Omega$, and uniform Lindeberg/Lyapunov bounds (e.g. $\sup _ {n}(𝔼 _ {n}\Vert X _ {n1}\Vert^{4+\eta} + 𝔼 _ {n}\vert e _ {n1}\vert^{4+\eta}) \lt \infty$ for some ${\eta \gt 0}$) so `Theorem 6.4` / `Theorem 6.5` yields (8.42), together with $\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$ under $ℙ _ {n}$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$. Correcting the printed sign slip, $𝑹^{\prime}\widehat{\beta} - 𝒄 = 𝑹^{\prime}(\widehat{\beta} - \beta _ {n}) + \delta n^{-1/2}$ substituted into (8.23) gives $\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta _ {n}) = (𝑰 _ {k} - \widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}𝑹^{\prime})\sqrt{n}(\widehat{\beta} - \beta _ {n}) - \widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}\delta \xrightarrow{d} \mathrm{N}(\delta _ {\mathrm{corr}}^{\ast}, 𝑽 _ {\beta}(𝑾))$ with $\delta _ {\mathrm{corr}}^{\ast} = -𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}\delta$ by `Theorem 6.6`, `Theorem 6.7`, and `Theorem 5.2` (cf. Newey and McFadden (1994, Section 9.2)). In particular, for $\widetilde{\beta} _ {\mathrm{emd}}$ ($𝑾 = 𝑽 _ {\beta}^{-1}$, ${\Omega \gt 0}$), the asymptotic second-moment (AMSE) matrix $𝑽 _ {\beta,\mathrm{emd}} + \delta _ {\mathrm{corr}}^{\ast}\delta _ {\mathrm{corr}}^{\ast\prime}$ satisfies $\mathop{\mathrm{AMSE}}\nolimits[\widetilde{\beta} _ {\mathrm{emd}}] \le \mathop{\mathrm{AMSE}}\nolimits[\widehat{\beta}] = 𝑽 _ {\beta}$ in the Loewner order if and only if $\delta^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}\delta \le 1$ (the asymptotic counterpart of Toro-Vizcarrondo and Wallace (1968, Theorem 1)).

**Note.** The preceding paragraphs compare the unrestricted representation with the restricted estimator under the local alternative. Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 914-920; proof lines 883-912; manuscript p. 214.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Toro-Vizcarrondo, Carlos and T. D. Wallace (1968): “A test of the mean square error criterion for restrictions in linear regression,” *Journal of the American Statistical Association*, 63, 558-572. · [DOI 10.1080/01621459.1968.11009275](https://doi.org/10.1080/01621459.1968.11009275)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L2093-L2232)

---

### Definition (8.14 nonlinear equality constraint)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
In some cases it is desirable to impose nonlinear constraints on the parameter vector $\beta$. They can be written as

$$
    r(\beta)=0 \qquad (8.44)
$$

where $r: ℝ^{k} \rightarrow ℝ^{q}$. This includes the linear constraints (8.1) as a special case. An example of (8.44) which cannot be written as (8.1) is $\beta _ {1} \beta _ {2}=1$, which is (8.44) with $r(\beta)=\beta _ {1} \beta _ {2}-1$.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: When $r : ℝ^{k} \to ℝ^{q}$ is continuous, the feasible set $B = \lbrace\beta \in ℝ^{k} : r(\beta) = 0\rbrace$ is closed in $ℝ^{k}$, though generally nonconvex and potentially disconnected (for example, $B = \lbrace(\beta _ {1}, \beta _ {2})^{\prime} \in ℝ^{2} : \beta _ {1}\beta _ {2} - 1 = 0\rbrace$ is a two-branch hyperbola); the linear constraint (8.1) is the affine case $r(\beta) = 𝑹^{\prime}\beta - 𝒄$. When $1 \le q \lt k$ and $r$ is continuously differentiable on an open neighborhood $U$ of $\beta _ {0} \in B$ with $\mathop{\mathrm{rank}}\nolimits(\frac{\partial}{\partial\beta}r(\beta _ {0})^{\prime}) = q$, the Implicit Function Theorem (Magnus and Neudecker (2019, Theorem 7.14)) implies that $B \cap U$ is a $(k - q)$-dimensional $C^{1}$ submanifold of $ℝ^{k}$ with tangent space $\ker(\frac{\partial}{\partial\beta}r(\beta _ {0}))$ at $\beta _ {0}$.

**Note.** Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 926-932; manuscript p. 215.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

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

---

### Assumption 8.3

**Depends on:** Definition (8.14 nonlinear equality constraint)

**Statement.**
**Assumption 8.3**

1. $r(\beta)=0$.
2. $r(\beta)$ is continuously differentiable at the true $\beta$.
3. $\mathop{\mathrm{rank}}\nolimits(𝑹)=q$, where $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$.

**Note (addendum).** Mathematical completion: For rigorous application of both the Lagrange multiplier theorem and the coordinatewise Mean Value Theorem (8.52) near the true parameter $\beta$, item 2 requires $r : ℝ^{k} \to ℝ^{q}$ to be Fréchet differentiable on an open ball $B(\beta, \delta _ {0}) \subset ℝ^{k}$ with transposed Jacobian $𝑹(b) := \frac{\partial}{\partial b}r(b)^{\prime} \in ℝ^{k \times q}$ continuous on $B(\beta, \delta _ {0})$ (at minimum differentiable on $B(\beta, \delta _ {0})$ and continuous at $\beta$), while item 3 assumes $1 \le q \le k$ and $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta)) = q$. Because $\lbrace M \in ℝ^{k \times q} : \mathop{\mathrm{rank}}\nolimits(M) = q\rbrace$ (characterized by $\det(M^{\prime}M) \gt 0$) is open, continuity of $b \mapsto 𝑹(b)$ at $\beta$ implies the existence of $\delta _ {1} \in (0, \delta _ {0}]$ such that $\mathop{\mathrm{rank}}\nolimits(𝑹(b)) = q$ (LICQ) holds for every $b \in B(\beta, \delta _ {1})$.

**Note.** Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 964-968; manuscript p. 215.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L2236-L2246)

---

### Theorem 8.10

**Depends on:** Definition (8.14 nonlinearly constrained estimators), Assumption 8.2, Assumption 8.3, Theorem 8.8, Definition (8.14 estimated covariance under nonlinear constraints), Assumption 7.2, Theorem 7.3, Theorem 7.6

**Regime.** i.i.d., finite fourth moments, positive definite regressor second moment, convergent positive definite weight, correct continuously differentiable restriction and full-rank derivative. Inherited: Assumptions 7.2, 8.2 and 8.3.

**Delivers.** Asymptotic normality of restricted MD and CLS with nonlinear equalities and the minimum asymptotic covariance at the efficient weight.

**Statement.**
**Theorem 8.10** Under Assumptions 7.2, 8.2, and 8.3, for $\widetilde{\beta}=\widetilde{\beta} _ {\mathrm{md}}$ and $\widetilde{\beta}=\widetilde{\beta} _ {\text {cls }}$ defined in (8.45) and (8.46),

$$
    \sqrt{n}(\widetilde{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}(𝑾)\right)
$$

as $n \rightarrow \infty$ where $𝑽 _ {\beta}(𝑾)$ is defined in (8.24). For $\widetilde{\beta} _ {\mathrm{cls}}, 𝑾=𝑸 _ {X X}$ and $𝑽 _ {\beta}(𝑾)=𝑽 _ {\text {cls }}$ as defined in Theorem 8.8. $𝑽 _ {\beta}(𝑾)$ is minimized with $𝑾=𝑽 _ {\beta}^{-1}$ in which case the asymptotic variance is

$$
    𝑽 _ {\beta}^{\ast}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} .
$$

**Referenced equations:**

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

$$
    \begin{gathered}
    𝑽 _ {\beta}(𝑾)=𝑽 _ {\beta}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} \cr
    -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \cr
    +𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \qquad (8.24)
    \end{gathered}
$$

$$
    ℒ(\beta, \lambda)=\frac{1}{2} J(\beta)+\lambda^{\prime} r(\beta) \qquad (8.47)
$$

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r\left(\widetilde{\beta} _ {\mathrm{md}}\right)^{\prime} . \qquad (8.48)
$$

**Proof.**
We show the result for the minimum distance estimator $\widetilde{\beta}=\widetilde{\beta} _ {\mathrm{md}}$ as the proof for the constrained least squares estimator is similar. For simplicity we assume that the constrained estimator is consistent $\widetilde{\beta} \xrightarrow[p]{ } \beta$. This can be shown with more effort, but requires a deeper treatment than appropriate for this textbook.

For each element $r _ {j}(\beta)$ of the $q$-vector $r(\beta)$, by the mean value theorem there exists a $\beta _ {j}^{\ast}$ on the line segment joining $\widetilde{\beta}$ and $\beta$ such that

$$
    r _ {j}(\widetilde{\beta})=r _ {j}(\beta)+\frac{\partial}{\partial \beta} r _ {j}\left(\beta _ {j}^{\ast}\right)^{\prime}(\widetilde{\beta}-\beta) . \qquad (8.52)
$$

Let $𝑹 _ {n}^{\ast}$ be the $k \times q$ matrix

$$
    𝑹^{\ast}=\left[\begin{array}{cccc}
    \frac{\partial}{\partial \beta} r _ {1}\left(\beta _ {1}^{\ast}\right) & \frac{\partial}{\partial \beta} r _ {2}\left(\beta _ {2}^{\ast}\right) & \cdots & \frac{\partial}{\partial \beta} r _ {q}\left(\beta _ {q}^{\ast}\right)
    \end{array}\right] .
$$

Since $\widetilde{\beta} \xrightarrow[p]{ } \beta$ it follows that $\beta _ {j}^{\ast} \xrightarrow[p]{ } \beta$, and by the CMT, $𝑹^{\ast} \xrightarrow[p]{ } 𝑹$. Stacking the (8.52), we obtain

$$
    r(\widetilde{\beta})=r(\beta)+𝑹^{\ast \prime}(\widetilde{\beta}-\beta) .
$$

Since $r(\widetilde{\beta})=0$ by construction and $r(\beta)=0$ by Assumption 8.1 this implies

$$
    0=𝑹^{\ast \prime}(\widetilde{\beta}-\beta) . \qquad (8.53)
$$

The first-order condition for (8.47) is $\widehat{𝑾}(\widehat{\beta}-\widetilde{\beta})=\widehat{𝑹} \widetilde{\lambda}$ where $\widehat{𝑹}$ is defined in (8.48). Premultiplying by $𝑹^{\ast \prime} \widehat{𝑾}^{-1}$, inverting, and using (8.53), we find

$$
    \widetilde{\lambda}=\left(𝑹^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹^{\ast \prime}(\widehat{\beta}-\widetilde{\beta})=\left(𝑹^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹^{\ast \prime}(\widehat{\beta}-\beta) .
$$

Thus

$$
    \widetilde{\beta}-\beta=\left(𝑰 _ {k}-\widehat{𝑾}^{-1} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime}\right)(\widehat{\beta}-\beta) . \qquad (8.54)
$$

From Theorem 7.3 and Theorem 7.6 we find

$$
    \begin{aligned}
    \sqrt{n}(\widetilde{\beta}-\beta) & =\left(𝑰 _ {k}-\widehat{𝑾}^{-1} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑾}^{-1} \widetilde{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime}\right) \sqrt{n}(\widehat{\beta}-\beta) \cr
    & \underset{d}{\longrightarrow}\left(𝑰 _ {k}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \mathrm{N}\left(0, 𝑽 _ {\beta}\right) \cr
    & =\mathrm{N}\left(0, 𝑽 _ {\beta}(𝑾)\right) .
    \end{aligned}
$$

**Note (printed slip).** The proof introduces the starred gradient matrix with a subscript n and then alternates between the forms with and without it.

**Note (printed slip).** Before (8.53) the proof cites Assumption 8.1 for the zero nonlinear restriction. Assumption 8.3, part 1, states it.

**Note (printed slip).** The final expansion prints a tilde over the last gradient inside the inverse. Equation (8.54) prints a hat.

**Note (addendum).** Mathematical completion (omitted proof of consistency $\widetilde{\beta} \xrightarrow{p} \beta$ and completion of KKT/MVT steps): Assume `Assumption 7.2`, `Assumption 8.2`, and `Assumption 8.3` (with $r \in C^{1}(B(\beta, \delta _ {0}))$; continuity of $r$ on $ℝ^{k}$, which makes $B := \lbrace b \in ℝ^{k} : r(b) = 0\rbrace$ closed, matters only for the existence of $\widetilde{\beta}$ and is not used below; for the efficient weight $𝑾 = 𝑽 _ {\beta}^{-1}$ via `Theorem 7.6`, additionally assume ${\Omega \gt 0}$). (1) *Self-contained proof of consistency and* $\sqrt{n}$*-tightness without compactness*: By `Result (8.5 CLS as minimum distance)`, $\widetilde{\beta} _ {\mathrm{cls}}$ is the special case $\widetilde{\beta} _ {\mathrm{md}}$ with $\widehat{𝑾} = \widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX} \gt 0$ (`Theorem 7.1`), so both estimators minimize $n^{-1}J(b) = (\widehat{\beta} - b)^{\prime}\widehat{𝑾}(\widehat{\beta} - b)$ over $b \in B$. Set $\lambda _ {0} := \lambda _ {\min}(𝑾) \gt 0$, $\Lambda _ {0} := \lambda _ {\max}(𝑾) \lt \infty$, and $\kappa := \Lambda _ {0}/\lambda _ {0} \ge 1$. On the event $E _ {n} := \lbrace\frac{1}{2}\lambda _ {0}𝑰 _ {k} \le \widehat{𝑾} \le 2\Lambda _ {0}𝑰 _ {k}\rbrace$ (which satisfies $ℙ(E _ {n}) \to 1$ by `Assumption 8.2`), feasibility of the true $\beta \in B$ ($r(\beta) = 0$) gives $\frac{1}{2}\lambda _ {0}\Vert\widetilde{\beta} - \widehat{\beta}\Vert^{2} \le (\widetilde{\beta} - \widehat{\beta})^{\prime}\widehat{𝑾}(\widetilde{\beta} - \widehat{\beta}) \le (\beta - \widehat{\beta})^{\prime}\widehat{𝑾}(\beta - \widehat{\beta}) \le 2\Lambda _ {0}\Vert\widehat{\beta} - \beta\Vert^{2}$, whence $\Vert\widetilde{\beta} - \beta\Vert \le \Vert\widetilde{\beta} - \widehat{\beta}\Vert + \Vert\widehat{\beta} - \beta\Vert \le (1 + 2\sqrt{\kappa})\Vert\widehat{\beta} - \beta\Vert$. Since $\Vert\widehat{\beta} - \beta\Vert = O _ {p}(n^{-1/2}) = o _ {p}(1)$ by `Theorem 7.3`, this immediately establishes both $\widetilde{\beta} \xrightarrow{p} \beta$ and $\widetilde{\beta} - \beta = O _ {p}(n^{-1/2})$! (2) *Justification of Lagrange FOC and matrix inversion*: Shrinking $\delta _ {1} \in (0, \delta _ {0}]$ so $\mathop{\mathrm{rank}}\nolimits(𝑹(b)) = q$ for all $b \in B(\beta, \delta _ {1})$, consistency implies $ℙ(\widetilde{\beta} \in B(\beta, \delta _ {1}),\thinspace \widehat{𝑾} \gt 0) \to 1$. On this event, LICQ holds at $\widetilde{\beta}$, so Lagrange's Theorem (Magnus and Neudecker (2019, Theorem 7.10)) yields a unique multiplier $\lambda _ {\mathrm{L}} \in ℝ^{q}$ solving $-n\widehat{𝑾}(\widehat{\beta} - \widetilde{\beta}) + \widehat{𝑹}\lambda _ {\mathrm{L}} = 0$, matching the proof's FOC with $\widetilde{\lambda} := n^{-1}\lambda _ {\mathrm{L}}$. Furthermore, because each segment point $\beta _ {j}^{\ast}$ in (8.52) satisfies $\Vert\beta _ {j}^{\ast} - \beta\Vert \le \Vert\widetilde{\beta} - \beta\Vert \xrightarrow{p} 0$, `Theorem 6.6` gives $𝑹 _ {n}^{\ast} \xrightarrow{p} 𝑹$ and $\widehat{𝑹} \xrightarrow{p} 𝑹$, so the (generally asymmetric) $q \times q$ matrix $𝑹 _ {n}^{\ast\prime}\widehat{𝑾}^{-1}\widehat{𝑹} \xrightarrow{p} 𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ is nonsingular w.p.a. 1 ($ℙ(\det(𝑹 _ {n}^{\ast\prime}\widehat{𝑾}^{-1}\widehat{𝑹}) \ne 0) \to 1$), justifying (8.54), and Slutsky's theorem (`Theorem 6.7`) with `Theorem 8.9` yields the Gaussian limit and optimality of $𝑾 = 𝑽 _ {\beta}^{-1}$.

**Note.** Section 8.16 gives the MD argument conditional on consistency of the constrained estimator and says the CLS proof is similar. The covariance function comes from Theorem 8.7, equation (8.24). Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 972-982; proof lines 1072-1122; manuscript p. 216.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3420-L3494). Also: [`theorem_8_10_eventually`](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3334-L3418), [`theorem_8_10`](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3026-L3303)

---

### Definition (8.14 estimated covariance under nonlinear constraints)

**Depends on:** Definition (8.14 nonlinearly constrained estimators), Definition (8.8 efficient minimum distance estimator), Assumption 8.3

**Statement.**
The asymptotic covariance matrix for the efficient minimum distance estimator can be estimated by

$$
    \widehat{𝑽} _ {\beta}^{\ast}=\widehat{𝑽} _ {\beta}-\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\beta}
$$

where

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r\left(\widetilde{\beta} _ {\mathrm{md}}\right)^{\prime} . \qquad (8.48)
$$

Standard errors for the elements of $\widetilde{\beta} _ {\mathrm{md}}$ are the square roots of the diagonal elements of $\widehat{𝑽} _ {\widetilde{\beta}}^{\ast}=n^{-1} \widehat{𝑽} _ {\beta}^{\ast}$.

**Note (addendum).** Mathematical completion: Here $\widetilde{\beta} _ {\mathrm{md}}$ denotes the efficient minimum distance estimator computed with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$. Well-posedness requires $\widehat{𝑽} _ {\beta} \ge 0$ and $\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \gt 0$ (which holds w.p.a. 1 under `Assumption 7.2`, `Assumption 8.3`, ${\Omega \gt 0}$, and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$). Writing $\widehat{𝑷} := 𝑰 _ {k} - \widehat{𝑽} _ {\beta}\widehat{𝑹}(\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹})^{-1}\widehat{𝑹}^{\prime}$ gives $\widehat{𝑽} _ {\beta}^{\ast} = \widehat{𝑷}\widehat{𝑽} _ {\beta}\widehat{𝑷}^{\prime} \ge 0$, ensuring real nonnegative standard errors $\sqrt{[\widehat{𝑽} _ {\widetilde{\beta}}^{\ast}] _ {jj}}$. Since $\widetilde{\beta} _ {\mathrm{md}} \xrightarrow{p} \beta$ (`Theorem 8.10`) and $b \mapsto \frac{\partial}{\partial b}r(b)^{\prime}$ is continuous at $\beta$ (`Assumption 8.3`), `Theorem 6.6` implies $\widehat{𝑹} \xrightarrow{p} 𝑹$ and $\widehat{𝑽} _ {\beta}^{\ast} \xrightarrow{p} 𝑽 _ {\beta}^{\ast}$.

**Note.** The covariance estimator uses the unrestricted covariance estimate and evaluates the gradient of the restriction at the constrained estimate. Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 984-996; manuscript p. 216.

---

### Definition (8.15 inequality-constrained estimators)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.5 minimum distance estimator)

**Statement.**
Inequality constraints on the parameter vector $\beta$ take the form

$$
    r(\beta) \geq 0 \qquad (8.49)
$$

for some function $r: ℝ^{k} \rightarrow ℝ^{q}$. The most common example is a non-negative constraint $\beta _ {1} \geq 0$.

The constrained least squares and minimum distance estimators can be written as

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{r(\beta) \geq 0}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.50)
$$

and

$$
    \widetilde{\beta} _ {\mathrm{md}}=\underset{r(\beta) \geq 0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) . \qquad (8.51)
$$

**Note (addendum).** Mathematical completion: In (8.49), $r(\beta) \ge 0$ denotes the coordinatewise partial order $r _ {j}(\beta) \ge 0$ for all $j = 1, \dots, q$. When $r : ℝ^{k} \to ℝ^{q}$ is continuous with nonempty feasible set $B _ {\ge} := \lbrace\beta \in ℝ^{k} : r(\beta) \ge 0\rbrace$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\widehat{𝑾} \gt 0$, coercivity of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J(\beta)$ ensures global minimizers exist on the closed set $B _ {\ge}$. Note that (8.50) and (8.51) are convex **quadratic programming** problems—with a *unique* global minimizer characterized by Karush–Kuhn–Tucker conditions (`hansen_2022_probabilitystatistics :: Definition (12.7 inequality-constrained minimum)`)—specifically when $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ is affine (more generally, convex programs when each $r _ {j}$ is concave so $B _ {\ge}$ is convex), whereas non-concave $r _ {j}$ (e.g. $\beta _ {1}^{2} - 1 \ge 0$) produce nonconvex feasible sets that can admit multiple minimizers.

**Note.** Section 8.15 Inequality Restrictions. Source passage: Ch_08/Ch_08.md, lines 1000-1018; manuscript p. 216.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Procedure (8.15 CLS with one non-negativity constraint)

**Depends on:** Definition (8.15 inequality-constrained estimators)

**Statement.**
Except in special cases the constrained estimators do not have simple algebraic solutions. An important exception is when there is a single non-negativity constraint, e.g. $\beta _ {1} \geq 0$ with $q=1$. In this case the constrained estimator can be found by the following approach. Compute the uncontrained estimator $\widehat{\beta}$. If $\widehat{\beta} _ {1} \geq 0$ then $\widetilde{\beta}=\widehat{\beta}$. Otherwise if $\widehat{\beta} _ {1}\lt0$ then impose $\beta _ {1}=0$ (eliminate the regressor $X _ {1}$ ) and re-estimate. This method yields the constrained least squares estimator. While this method works when there is a single non-negativity constraint, it does not immediately generalize to other contexts.

**Note (addendum).** Mathematical completion (proof of validity for $q = 1$ and counterexample for $q \ge 2$): Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($\widehat{𝑸} _ {XX} \gt 0$). By `Result (8.5 CLS as minimum distance)`, minimizing $\mathop{\mathrm{SSE}}\nolimits(\beta)$ over $B _ {+} := \lbrace\beta \in ℝ^{k} : \beta _ {1} \ge 0\rbrace$ is equivalent to minimizing the strictly convex function $J^{0}(\beta) = n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑸} _ {XX}(\widehat{\beta} - \beta)$ over $B _ {+}$. If $\widehat{\beta} _ {1} \ge 0$, then $\widehat{\beta} \in B _ {+}$ achieves the global minimum $J^{0}(\widehat{\beta}) = 0 \le J^{0}(\beta)$ for all $\beta \in B _ {+}$, so $\widetilde{\beta} _ {\mathrm{cls}} = \widehat{\beta}$. If $\widehat{\beta} _ {1} \lt 0$, let $\beta^{\ast} \in B _ {+}$ be the unique global minimizer on $B _ {+}$: if $\beta _ {1}^{\ast} \gt 0$ held, $\beta^{\ast}$ would lie in the open interior $\lbrace\beta _ {1} \gt 0\rbrace$ where $\nabla J^{0}(\beta^{\ast}) = -2n\widehat{𝑸} _ {XX}(\widehat{\beta} - \beta^{\ast}) = 0$ would force $\beta^{\ast} = \widehat{\beta}$, contradicting $\widehat{\beta} _ {1} \lt 0$; hence $\beta _ {1}^{\ast} = 0$, so $\beta^{\ast} = \mathop{\mathrm{argmin}}\nolimits _ {\beta _ {1} = 0}\mathop{\mathrm{SSE}}\nolimits(\beta)$, which eliminates $X _ {1}$ by `Result (8.3 CLS under an exclusion restriction)`. For $q \ge 2$ inequalities (e.g. $\beta _ {1} \ge 0, \beta _ {2} \ge 0$), eliminating every regressor with a negative unconstrained estimate fails under regressor correlation: for $k = 2$, $\widehat{𝑸} _ {XX} = \bigl[\substack{1\cr -0.8}\mkern4mu \substack{-0.8\cr 1}\bigr] \gt 0$, and $\widehat{\beta} = (-0.5, -0.1)^{\prime}$ (both negative), imposing $\beta _ {1} = \beta _ {2} = 0$ gives $n^{-1}J^{0}(0, 0) = 0.18$, whereas imposing only $\beta _ {1} = 0$ shifts $\widetilde{\beta} _ {2}$ to $+0.3 \gt 0$ and attains the true global minimum $n^{-1}J^{0}(0, 0.3) = 0.09 \lt 0.18$.

**Note.** Section 8.15 Inequality Restrictions. Source passage: Ch_08/Ch_08.md, lines 1020-1020; manuscript p. 216.

---

### Result (8.15 inequality constraint at the boundary)

**Depends on:** Definition (8.15 inequality-constrained estimators)

**Regime.** Correct inequality with a strictly interior or boundary value. The one-dimensional boundary example assumes a centered Gaussian unrestricted limit and true parameter zero. No moment condition is stated here.

**Delivers.** Unrestricted limiting law in the interior and a censored Gaussian limit for the scalar non-negativity example at zero.

**Statement.**
Inference on inequality-constrained estimators is unfortunately quite challenging. The conventional asymptotic theory gives rise to the following dichotomy. If the true parameter satisfies the strict inequality $r(\beta)\gt0$ then asymptotically the estimator is not subject to the constraint and the inequality-constrained estimator has an asymptotic distribution equal to the unconstrained case. However if the true parameter is on the boundary, e.g., $r(\beta)=0$, then the estimator has a truncated structure. This is easiest to see in the one-dimensional case. If we have an estimator $\widehat{\beta}$ which satisfies $\sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ } Z=\mathrm{N}\left(0, V _ {\beta}\right)$ and $\beta=0$, then the constrained estimator $\widetilde{\beta}=\max [\widehat{\beta}, 0]$ will have the asymptotic distribution $\sqrt{n} \widetilde{\beta} \xrightarrow[d]{ } \max [Z, 0]$, a "half-normal" distribution.

**Proof.** Not proved in source.

**Note (addendum).** The text calls the limit max[Z, 0] “half-normal”. That variable has probability one half at zero (a normal censored at zero); the name half-normal is more often used for &#124;Z&#124;.

**Note (addendum).** Mathematical completion (omitted proofs for interior and boundary regimes, multivariate tangent-cone projection, and non-uniformity): (1) *Strict interior regime*: Assume `Assumption 7.2`, `Assumption 8.2` ($\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$), and $r : ℝ^{k} \to ℝ^{q}$ continuous at the true $\beta _ {0}$ with $r _ {j}(\beta _ {0}) \gt 0$ for every $j = 1, \dots, q$. Then $U := \lbrace b \in ℝ^{k} : r _ {j}(b) \gt 0\nobreakspace\forall j\rbrace$ is an open neighborhood of $\beta _ {0}$ contained in $B _ {\ge} := \lbrace b : r(b) \ge 0\rbrace$. Since $\widehat{\beta} \xrightarrow{p} \beta _ {0}$ (`Theorem 7.1`), $ℙ(\widehat{\beta} \in U,\thinspace \widehat{𝑾} \gt 0) \to 1$; on this event, $\widehat{\beta} \in B _ {\ge}$ attains the global unconstrained minimum $J(\widehat{\beta}) = 0 \le J(b)$ (and $\mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) \le \mathop{\mathrm{SSE}}\nolimits(b)$ by (8.21)), so $\widetilde{\beta} = \widehat{\beta}$ identically and $\sqrt{n}(\widetilde{\beta} - \beta _ {0}) = \sqrt{n}(\widehat{\beta} - \beta _ {0}) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$ by `Theorem 7.3`. (2) *Scalar boundary regime*: For $k = q = 1$, $r(\beta) = \beta \ge 0$, $\beta _ {0} = 0$, and any $\widehat{W} _ {n} \gt 0$, minimizing $n\widehat{W} _ {n}(\widehat{\beta} - \beta)^{2}$ over $[0, \infty)$ yields $\widetilde{\beta} = \max(\widehat{\beta}, 0)$; since $u \mapsto \max(u, 0)$ is continuous on $ℝ$ and positively homogeneous of degree ${1}$, $\sqrt{n}(\widetilde{\beta} - 0) = \max(\sqrt{n}\widehat{\beta}, 0) \xrightarrow{d} \max(Z, 0)$ ($Z \sim \mathrm{N}(0, V _ {\beta}){}$) by `Theorem 6.7`. (3) *General boundary theory and inference caveat*: When $r \in C^{1}$ near $\beta _ {0}$ and the active subvector $r _ {𝒜}(\beta _ {0}) = 0$ ($r _ {𝒜^{c}}(\beta _ {0}) \gt 0$) has full-rank Jacobian $𝑹 _ {𝒜}$, $\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta _ {0}) \xrightarrow{d} \mathop{\mathrm{argmin}}\nolimits _ {h \in ℝ^{k} : 𝑹 _ {𝒜}^{\prime}h \ge 0}(Z - h)^{\prime}𝑾(Z - h)$ ($Z \sim \mathrm{N}(0, 𝑽 _ {\beta}){}$), the $𝑾$-metric projection onto the tangent cone (Andrews (1999, Theorem 1); Fang and Santos (2019, Theorem 2.1)); moreover, convergence is *non-uniform* over $\beta _ {n} \ge 0$ near ${0}$ (along $\beta _ {n} = cn^{-1/2}$ with $c \ge 0$, $\sqrt{n}(\widetilde{\beta} - \beta _ {n}) \xrightarrow{d} \max(Z + c, 0) - c$), invalidating standard normal-table and naive nonparametric bootstrap inference on the boundary (Fang and Santos (2019, Theorem 3.1)).

**Note.** Section 8.15 Inequality Restrictions. Source passage: Ch_08/Ch_08.md, lines 1024-1024; manuscript p. 216-217.

**Note (references).** (1) Andrews, Donald W. K. (1999): “Estimation when a parameter is on a boundary,” *Econometrica*, 67, 1341-1383. · [DOI 10.1111/1468-0262.00082](https://doi.org/10.1111/1468-0262.00082) (2) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3673-L3774). Also: [`result_8_15_inequality_constraint_boundary`](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3498-L3671)

---

[Previous part](part_04.md) · End of [`ch08`](../ch08.md)
