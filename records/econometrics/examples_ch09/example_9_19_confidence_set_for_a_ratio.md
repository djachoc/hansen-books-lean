[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.19 confidence set for a ratio)

**Depends on:** Definition (9.19 test statistic inversion), Result (9.19 coverage of an inverted test), Example (9.17 ratio of coefficients)

**Statement.**
Now suppose that the parameter of interest $\theta=r(\beta)$ is a nonlinear function of the coefficient vector $\beta$. In this case the standard confidence interval for $\theta$ is the set $\widehat{C}$ as in (9.16) where $\widehat{\theta}=r(\widehat{\beta})$ is the point estimator and $s(\widehat{\theta})=\sqrt{\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}}$ is the delta method standard error. This confidence interval is inverting the t-test based on the nonlinear hypothesis $r(\beta)=\theta$. The trouble is that in Section 9.17 we learned that there is no unique t-statistic for tests of nonlinear hypotheses and that the choice of parameterization matters greatly.

For example, if $\theta=\beta _ {1} / \beta _ {2}$ then the coverage probability of the standard interval (9.16) is 1 minus the probability of the Type I error, which as shown in Table 8.2 can be far from the nominal 5\%.

In this example a good solution is the same as discussed in Section 9.17 - to rewrite the hypothesis as a linear restriction. The hypothesis $\theta=\beta _ {1} / \beta _ {2}$ is the same as $\theta \beta _ {2}=\beta _ {1}$. The t-statistic for this restriction is

$$
    T(\theta)=\frac{\widehat{\beta} _ {1}-\widehat{\beta} _ {2} \theta}{\left(𝑹^{\prime} \widehat{𝑽} _ {\widehat{\beta}} 𝑹\right)^{1 / 2}}
$$

where

$$
    𝑹=\binom{1}{-\theta}
$$

and $\widehat{𝑽} _ {\widehat{\beta}}$ is the covariance matrix for ( $\widehat{\beta} _ {1} \widehat{\beta} _ {2}$ ). A 95\% confidence interval for $\theta=\beta _ {1} / \beta _ {2}$ is the set of values of $\theta$ such that $\vert T(\theta)\vert \leq 1.96$. Since $T(\theta)$ is a nonlinear function of $\theta$ one method to find the confidence set is grid search over $\theta$.

**Referenced equations:**

$$
    \widehat{C}=[\widehat{\theta}-1.96 \times s(\widehat{\theta}), \quad \widehat{\theta}+1.96 \times s(\widehat{\theta})]=\lbrace\theta:\vert T(\theta)\vert \leq 1.96\rbrace . \qquad (9.16)
$$

**Note (printed slip).** The text says the Type I error of the ratio test is “shown in Table 8.2”; Chapter 8 has no such table, and the simulation results for β₁/β₂ = θ₀ are in Table 9.3 (Section 9.17).

**Note (addendum).** Mathematical completion (closed-form Fieller (1954) quadratic solution without grid search): Let $\widehat{𝑽} _ {\widehat{\beta},(1,2)} = \bigl[\substack{v _ {11}\cr v _ {12}}\mkern4mu \substack{v _ {12}\cr v _ {22}}\bigr] \gt 0$ ($\det\widehat{𝑽} _ {\widehat{\beta},(1,2)} = v _ {11}v _ {22} - v _ {12}^{2} \gt 0$) and $c \gt 0$ ($c = 1.96$). Squaring $\vert T(\theta)\vert \le c$ rewrites the inverted set $\widehat{C} _ {\mathrm{F}} = \lbrace\theta \in ℝ : (\widehat{\beta} _ {1} - \widehat{\beta} _ {2}\theta)^{2} \le c^{2}(v _ {11} - 2v _ {12}\theta + v _ {22}\theta^{2})\rbrace = \lbrace\theta \in ℝ : A\theta^{2} - 2B\theta + C \le 0\rbrace$ as a closed-form quadratic sublevel set with $A := \widehat{\beta} _ {2}^{2} - c^{2}v _ {22}$, $B := \widehat{\beta} _ {1}\widehat{\beta} _ {2} - c^{2}v _ {12}$, $C := \widehat{\beta} _ {1}^{2} - c^{2}v _ {11}$, and reduced discriminant $\frac{\Delta}{4} := B^{2} - AC = c^{2}\det(\widehat{𝑽} _ {\widehat{\beta},(1,2)})[W _ {12}(0, 0) - c^{2}]$, where $W _ {12}(0, 0) := (\widehat{\beta} _ {1}, \widehat{\beta} _ {2})\widehat{𝑽} _ {\widehat{\beta},(1,2)}^{-1}(\widehat{\beta} _ {1}, \widehat{\beta} _ {2})^{\prime}$ is the joint ${2}$-df Wald statistic for $\beta _ {1} = \beta _ {2} = 0$: (1) if $\vert t _ {2}\vert := \vert\widehat{\beta} _ {2}\vert/\sqrt{v _ {22}} \gt c$ ($A \gt 0$, i.e. $\beta _ {2} = 0$ is rejected at level $\alpha$), then $W _ {12}(0, 0) \ge t _ {2}^{2} \gt c^{2}$ forces ${\Delta \gt 0}$ automatically, so $\widehat{C} _ {\mathrm{F}} = [\frac{B - \sqrt{\Delta/4}}{A},\thinspace \frac{B + \sqrt{\Delta/4}}{A}]$ is a **nonempty compact interval**; (2) if $\vert t _ {2}\vert \lt c$ ($A \lt 0$, weak denominator) and $W _ {12}(0, 0) \gt c^{2}$ (${\Delta \gt 0}$), $\widehat{C} _ {\mathrm{F}} = (-\infty, \frac{B + \sqrt{\Delta/4}}{A}] \cup [\frac{B - \sqrt{\Delta/4}}{A}, +\infty)$ is the **union of two disjoint unbounded rays**; (3) if $\vert t _ {2}\vert \lt c$ and $W _ {12}(0, 0) \le c^{2}$ (${\Delta \le 0}$), $\widehat{C} _ {\mathrm{F}} = ℝ$ (with boundary $\vert t _ {2}\vert = c$ yielding a half-line when $B \neq 0$ and $ℝ$ when $B = 0$; Fieller (1954); Dufour (1997, Theorem 3.1)). Note also that at $\beta _ {2} = 0$ with $\beta _ {1} \neq 0$, $T(\theta)$ is undefined for $\theta = \beta _ {1}/\beta _ {2}$, whereas for any fixed $\theta \in ℝ$ the linear-form test rejects $\beta _ {1} = \theta\beta _ {2}$ w.p.a. 1.

**Note.** Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 823-839; manuscript p. 243-244.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)
