[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.9

**Depends on:** Definition (5.10 symmetric coefficient interval), Theorem 5.8, Exercise 5.8

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Two-sided interval using the Student t quantile and the classical standard error.

**Delivers.** Exact coefficient coverage of 1 − α.

**Statement.**
**Theorem 5.9** In the normal regression model, (5.8) with $c=F^{-1}(1-\alpha / 2)$ has coverage probability $ℙ[\beta \in \widehat{C}]=1-\alpha$.

**Referenced equations:**

$$
    \widehat{C}=[\widehat{\beta}-c \times s(\widehat{\beta}), \quad \widehat{\beta}+c \times s(\widehat{\beta})] \qquad (5.8)
$$

**Proof.**
The coverage probability of this confidence interval is

$$
    \begin{aligned}
    ℙ[\beta \in \widehat{C}] & =ℙ[\vert T(\beta)\vert \leq c] \cr
    & =ℙ[-c \leq T(\beta) \leq c] . \qquad (5.9)
    \end{aligned}
$$

Since the t-statistic $T(\beta)$ has the $t _ {n-k}$ distribution, (5.9) equals $F(c)-F(-c)$, where $F(u)$ is the student $t$ distribution function with $n-k$ degrees of freedom. Since $F(-c)=1-F(c)$ (see Exercise 5.8), we can write (5.9) as

$$
    ℙ[\beta \in \widehat{C}]=2 F(c)-1 .
$$

This is the **coverage probability** of the interval $\widehat{C}$, and only depends on the constant $c$.

As we mentioned before, a confidence interval has the coverage probability $1-\alpha$. This requires selecting the constant $c$ so that $F(c)=1-\alpha / 2$. This holds if $c$ equals the $1-\alpha / 2$ quantile of the $t _ {n-k}$ distribution. As there is no closed form expression for these quantiles we compute their values numerically. For example, by `tinv(1-alpha/2,n-k)` in MATLAB. With this choice the confidence interval (5.8) has exact coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$, $n \gt k \ge 1$, $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$. Two analytical details make the proof self-contained without relying on unverified `Exercise 5.8`: (1) By `Theorem 5.8`, $T(\beta _ {j}) \sim t _ {n-k}$ both conditionally on $𝑿$ and unconditionally, with continuous strictly positive density $f _ {n-k}(u) = \frac{\Gamma((n-k+1)/2)}{\sqrt{(n-k)\pi}\Gamma((n-k)/2)}\bigl(1 + \frac{u^{2}}{n-k}\bigr)^{-(n-k+1)/2} \gt 0$ on $ℝ$, so $ℙ(s(\widehat{\beta} _ {j}) \gt 0) = 1$, $ℙ(T(\beta _ {j}) = -c) = 0$ (justifying $ℙ[-c \le T(\beta _ {j}) \le c] = F(c) - F(-c)$ without a point-mass correction at $-c$), and $F : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection, ensuring a unique $c = F^{-1}(1 - \alpha/2) \gt 0$ since $1 - \alpha/2 \in (1/2, 1)$ and $F(0) = 1/2$. (2) Because $f _ {n-k}(-u) = f _ {n-k}(u)$ on $ℝ$ and $\int _ {-\infty}^{\infty} f _ {n-k}(v)\thinspace dv = 1$, substituting $v = -w$ gives $F(-c) = \int _ {-\infty}^{-c} f _ {n-k}(w)\thinspace dw = \int _ {c}^{\infty} f _ {n-k}(v)\thinspace dv = 1 - F(c)$. Hence $ℙ[\beta _ {j} \in \widehat{C} \mid 𝑿] = ℙ[\beta _ {j} \in \widehat{C}] = 2F(c) - 1 = 1 - \alpha$ holds both conditionally on $𝑿$ and unconditionally.

**Note.** The text converts interval coverage into a two-sided t probability and solves for the quantile. The proof uses the symmetry identity of Exercise 5.8, marked UNVERIFIED. Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 482-482; proof lines 462-479; manuscript p. 148.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1004-L1073)
