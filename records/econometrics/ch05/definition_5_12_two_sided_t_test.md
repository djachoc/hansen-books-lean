[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.12 two-sided t test)

**Depends on:** Definition (5.12 hypothesis testing), Definition (5.9 t-ratio)

**Statement.**
The standard statistic to test $ℍ _ {0}$ against $ℍ _ {1}$ is the absolute value of the t-statistic

$$
    \vert T\vert=\left\vert\frac{\widehat{\beta}-\beta _ {0}}{s(\widehat{\beta})}\right\vert . \qquad (5.14)
$$

If $ℍ _ {0}$ is true then we expect $\vert T\vert$ to be small, but if $ℍ _ {1}$ is true then we would expect $\vert T\vert$ to be large. Hence the standard rule is to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ for large values of the t-statistic $\vert T\vert$ and otherwise fail to reject $ℍ _ {0}$. Thus the hypothesis test takes the form

$$
    \text { Reject } ℍ _ {0} \text { if }\vert T\vert\gt c \text {. }
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $s^{2} \gt 0$ (so $s(\widehat{\beta} _ {j}) \gt 0$), and nonnegativity of the critical value $c \ge 0$. Under `Definition (5.5 normal regression model)` with $\sigma^{2} \gt 0$ at an arbitrary true parameter $\beta _ {j} \in ℝ$, decomposing $T = \frac{\widehat{\beta} _ {j} - \beta _ {j}}{s(\widehat{\beta} _ {j})} + \frac{\beta _ {j} - \beta _ {0}}{s(\widehat{\beta} _ {j})} = \frac{Z _ {j} + \delta _ {j}(𝑿)}{\sqrt{Q/(n - k)}}$ where $\delta _ {j}(𝑿) := (\beta _ {j} - \beta _ {0})/\sqrt{\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj}}$ shows that conditional on $𝑿$, $T$ follows a noncentral $t _ {n-k}(\delta _ {j}(𝑿))$ distribution, whose stochastic dominance in $\vert\delta _ {j}(𝑿)\vert$ makes $ℙ _ {\beta _ {j}}(\vert T\vert \gt c \mid 𝑿) \gt \alpha$ strictly increasing in $\vert\beta _ {j} - \beta _ {0}\vert$ (so the two-sided $t$-test is strictly unbiased).

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 549-559; manuscript p. 150.
