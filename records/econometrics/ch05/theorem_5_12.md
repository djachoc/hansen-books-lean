[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.12

**Depends on:** Definition (5.12 two-sided t test), Definition (5.12 critical value and significance level), Theorem 5.8

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Single coefficient null hypothesis at its specified value.

**Delivers.** Exact size α for the two-sided t test.

**Statement.**
**Theorem 5.12** In the normal regression model if the null hypothesis (5.13) is true, then for $\vert T\vert$ defined in (5.14) $T \sim t _ {n-k}$. If $c$ is set so that $ℙ\left[\left\vert t _ {n-k}\right\vert \geq c\right]=$ $\alpha$,then the test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt c$ " has significance level $\alpha$.

**Referenced equations:**

$$
    ℍ _ {0}: \beta=\beta _ {0} . \qquad (5.13)
$$

$$
    \vert T\vert=\left\vert\frac{\widehat{\beta}-\beta _ {0}}{s(\widehat{\beta})}\right\vert . \qquad (5.14)
$$

**Proof.**
When the null hypothesis is true $T$ has an exact $t _ {n-k}$ distribution in the normal regression model. Thus for a given value of $c$ the probability of false rejection is

$$
    \begin{aligned}
    ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {0}\right] & =ℙ\left[\vert T\vert\gt c \mid ℍ _ {0}\right] \cr
    & =ℙ\left[T\gt c \mid ℍ _ {0}\right]+ℙ\left[T\lt-c \mid ℍ _ {0}\right] \cr
    & =1-F(c)+F(-c) \cr
    & =2(1-F(c))
    \end{aligned}
$$

where $F(u)$ is the $t _ {n-k}$ distribution function. This is the probability of false rejection and is decreasing in the critical value $c$.

We then select $c$ so that $F(c)=1-\alpha / 2$, which means that $c$ is the $1-\alpha / 2$ quantile (inverse CDF) of the $t _ {n-k}$ distribution, the same as used for confidence intervals. With this choice the decision rule "Reject $ℍ _ {0}$ if $\vert T\vert\gt c$ " has a significance level (false rejection probability) of $\alpha$.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$, $n \gt k \ge 1$, $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and $\beta _ {j} = \beta _ {0}$. Under $ℍ _ {0}$, `Theorem 5.8` gives $T \sim t _ {n-k}$ both conditionally on $𝑿$ and unconditionally. Notice three exact details in the size derivation: (i) for $\alpha \in (0, 1)$, $1 - \alpha/2 \in (1/2, 1)$ implies $c = F^{-1}(1 - \alpha/2) \gt F^{-1}(1/2) = 0$, so the tail events $\lbrace T \gt c\rbrace$ and $\lbrace T \lt -c\rbrace$ are disjoint; (ii) because $t _ {n-k}$ has a continuous Lebesgue density, $ℙ(\vert t _ {n-k}\vert = c) = 0$ and $ℙ(T = -c) = 0$, reconciling the weak inequality $ℙ[\vert t _ {n-k}\vert \ge c] = \alpha$ in the theorem statement with the strict rejection rule $\vert T\vert \gt c$ and validating $ℙ(T \lt -c) = F(-c)$; and (iii) symmetry $F(-c) = 1 - F(c)$ yields $ℙ(\vert T\vert \gt c \mid 𝑿) = ℙ(\vert T\vert \gt c) = 2(1 - F(c)) = \alpha$ both conditionally on $𝑿$ and unconditionally (moreover, $\vert T\vert \gt c \iff \beta _ {0} \notin \widehat{C}$ for $\widehat{C}$ in `Theorem 5.9`).

**Note.** The end of folio 150 sums both tails under the null and selects the critical value. Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 577-577; proof lines 562-573, 575-575; manuscript p. 151.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1726-L1773)
