[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.10

**Depends on:** Definition (5.10 symmetric coefficient interval), Theorem 5.9

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). At least 61 residual degrees of freedom.

**Delivers.** Coverage of at least 0.95 for the two-standard-error interval.

**Statement.**
**Theorem 5.10** In the normal regression model, if $n-k \geq 61$ then (5.10) has coverage probability $ℙ[\beta \in \widehat{C}] \geq 0.95$.

**Proof.**
When the degree of freedom is large the distinction between the student $t$ and the normal distribution is negligible. In particular, for $n-k \geq 61$ we have $c \leq 2.00$ for a 95\% interval. Using this value we obtain the most commonly used confidence interval in applied econometric practice:

$$
    \widehat{C}=[\widehat{\beta}-2 s(\widehat{\beta}), \quad \widehat{\beta}+2 s(\widehat{\beta})] . \qquad (5.10)
$$

**Note (addendum).** Mathematical completion: Under the hypotheses of `Theorem 5.9` with integer residual degrees of freedom $r := n - k \ge 61$, we prove rigorously that $ℙ[\beta _ {j} \in \widehat{C} \mid 𝑿] = ℙ[\beta _ {j} \in \widehat{C}] = 2F _ {r}(2) - 1 \ge 0.95$ (and that $r = 61$ is sharp). First, by `hansen_2022_probabilitystatistics :: Theorem 5.20`, for $T _ {r} = Z/\sqrt{Q _ {r}/r} \sim t _ {r}$ ($Z \sim \mathrm{N}(0, 1) \perp Q _ {r} \sim \chi _ {r}^{2}$) and any fixed $x \gt 0$, conditioning on $Q _ {r}$ gives $2F _ {r}(x) - 1 = ℙ(\vert T _ {r}\vert \le x) = 𝔼[\psi(Q _ {r}/r)]$ where $\psi(u) := 2\Phi(xu^{1/2}) - 1$ on $(0, \infty)$. Differentiating twice gives $\psi'(u) = xu^{-1/2}\phi(xu^{1/2}) \gt 0$ and $\psi''(u) = -\frac{1}{2}xu^{-3/2}\phi(xu^{1/2})(1 + x^{2}u) \lt 0$ for all $u \gt 0$, so $\psi$ is strictly concave on $(0, \infty)$. Coupling $S _ {r+1} = \sum _ {i=1}^{r+1} Z _ {i}^{2} \sim \chi _ {r+1}^{2}$ and $S _ {r,(-m)} = \sum _ {i \ne m} Z _ {i}^{2} \sim \chi _ {r}^{2}$ for i.i.d. $Z _ {1}, \dots, Z _ {r+1} \sim \mathrm{N}(0, 1)$ gives $\frac{S _ {r+1}}{r+1} = \frac{1}{r+1}\sum _ {m=1}^{r+1}\frac{S _ {r,(-m)}}{r}$, so strict concavity of $\psi$ yields $𝔼[\psi(S _ {r+1}/(r+1))] \gt \frac{1}{r+1}\sum _ {m=1}^{r+1}𝔼[\psi(S _ {r,(-m)}/r)] = 𝔼[\psi(Q _ {r}/r)]$; thus $r \mapsto 2F _ {r}(2) - 1$ is strictly increasing in $r \ge 1$ (and $r \mapsto F _ {r}^{-1}(0.975)$ is strictly decreasing toward $\Phi^{-1}(0.975) \approx 1.95996$). Direct numerical evaluation of the incomplete beta representation $2F _ {r}(2) - 1 = I _ {4/(r+4)}(1/2, r/2)$ at $r = 61$ gives $2F _ {61}(2) - 1 \approx 0.950042 \gt 0.95$ ($F _ {61}^{-1}(0.975) \approx 1.99962 \lt 2$), whereas at $r = 60$, $2F _ {60}(2) - 1 \approx 0.949967 \lt 0.95$ ($F _ {60}^{-1}(0.975) \approx 2.00030 \gt 2$), so $2F _ {r}(2) - 1 \gt 0.95$ for every $r = n - k \ge 61$.

**Note.** The paragraph and formula preceding the box compare the 95% critical value with 2. Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 492-492; proof lines 484-488; manuscript p. 149.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1572-L1610)
