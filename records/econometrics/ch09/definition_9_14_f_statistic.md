[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.14 F statistic)

**Depends on:** Definition (9.13 homoskedastic minimum distance statistic)

**Statement.**
In Section 5.13 we introduced the $F$ test for exclusion restrictions in the normal regression model. In this section we generalize this test to a broader set of restrictions. Let $B _ {0} \subset ℝ^{k}$ be a constrained parameter space which imposes $q$ restrictions on $\beta$.

Let $\widehat{\beta} _ {\text {ols }}$ be the unrestricted least squares estimator and let $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\text {ols }}\right)^{2}$ be the associated estimator of $\sigma^{2}$. Let $\widetilde{\beta} _ {\text {cls }}$ be the CLS estimator (9.11) satisfying $\widetilde{\beta} _ {\text {cls }} \in B _ {0}$ and let $\widetilde{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {\text {cls }}\right)^{2}$ be the associated estimator of $\sigma^{2}$. The $F$ statistic for testing $ℍ _ {0}: \beta \in B _ {0}$ is

$$
    F=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (9.12)
$$

We can alternatively write

$$
    F=\frac{\mathop{\mathrm{SSE}}\nolimits\left(\widetilde{\beta} _ {\mathrm{cls}}\right)-\mathop{\mathrm{SSE}}\nolimits\left(\widehat{\beta} _ {\mathrm{ols}}\right)}{q s^{2}} \qquad (9.13)
$$

where $\mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}$ is the sum-of-squared errors.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\text {cls }}=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J^{0}(\beta)=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (9.11)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (9.12)–(9.13) requires $n \gt k$, $q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, nonempty closed $B _ {0} \subseteq ℝ^{k}$, and $\widehat{\sigma}^{2} \gt 0$ ($s^{2} = \frac{n}{n - k}\widehat{\sigma}^{2} \gt 0$). Multiplying numerator and denominator of (9.12) by $n$ gives $F = \frac{n(\widetilde{\sigma}^{2} - \widehat{\sigma}^{2})/q}{n\widehat{\sigma}^{2}/(n - k)} = \frac{\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}})}{qs^{2}} = \frac{J^{0}}{q} \ge 0$ identically for *any* (linear or nonlinear) constraint set $B _ {0}$. (Precision note on the Section 9.14 prose rule of thumb stating that the $5{\char"25}$ critical value for $F$ is less than ${2}$ for $q \ge 7$: in fact $\chi _ {7}^{2}(0.95)/7 \approx 14.0671/7 \approx 2.0096 \gt 2$ and $F _ {7,n-k}(0.95) \gt 2.0096$ for all finite $n - k$, whereas $\chi _ {q}^{2}(0.95)/q \lt 2$ holds strictly for $q \ge 8$, starting at $\chi _ {8}^{2}(0.95)/8 \approx 1.9384$.)

**Note.** Section 9.14 F Tests. Source passage: Ch_09/Ch_09.md, lines 462-476; manuscript p. 234.
