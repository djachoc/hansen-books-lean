[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.13 homoskedastic minimum distance statistic)

**Depends on:** Definition (9.12 minimum distance statistic)

**Statement.**
If we set $\widehat{𝑾}=\widehat{𝑸} _ {X X} / s^{2}$ in (9.8) we obtain the criterion (8.20)

$$
    J^{0}(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑸} _ {X X}(\widehat{\beta}-\beta) / s^{2} .
$$

A minimum distance statistic for $ℍ _ {0}: \beta \in B _ {0}$ is

$$
    J^{0}=\min _ {\beta \in B _ {0}} J^{0}(\beta) .
$$

Equation (8.21) showed that $\mathop{\mathrm{SSE}}\nolimits(\beta)=n \widehat{\sigma}^{2}+s^{2} J^{0}(\beta)$. So the minimizers of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J^{0}(\beta)$ are identical. Thus the constrained minimizer of $J^{0}(\beta)$ is constrained least squares

$$
    \widetilde{\beta} _ {\text {cls }}=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} J^{0}(\beta)=\underset{\beta \in B _ {0}}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (9.11)
$$

and therefore

$$
    J _ {n}^{0}=J _ {n}^{0}\left(\widetilde{\beta} _ {\mathrm{cls}}\right)=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{cls}}\right)^{\prime} \widehat{𝑸} _ {X X}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{cls}}\right) / s^{2} .
$$

**Referenced equations:**

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) \qquad (9.8)
$$

$$
    J^{0}(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑸} _ {X X}(\widehat{\beta}-\beta) . \qquad (8.20)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{SSE}}\nolimits(\beta) & =\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n}\left(X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) \cr
    & =n \widehat{\sigma}^{2}+J^{0}(\beta) \qquad (8.21)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Note the rescaling convention relative to Chapter 8: in (8.20)–(8.21), $J _ {\mathrm{Ch8}}^{0}(\beta) = n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑸} _ {XX}(\widehat{\beta} - \beta)$ is unscaled by $s^{2}$ so $\mathop{\mathrm{SSE}}\nolimits(\beta) = n\widehat{\sigma}^{2} + J _ {\mathrm{Ch8}}^{0}(\beta)$, whereas Section 9.13 divides by $s^{2} \gt 0$ ($n \gt k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$) to define $J^{0}(\beta) = J _ {\mathrm{Ch8}}^{0}(\beta)/s^{2}$, yielding $\mathop{\mathrm{SSE}}\nolimits(\beta) = n\widehat{\sigma}^{2} + s^{2}J^{0}(\beta)$ and $J _ {n}^{0} = [\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})]/s^{2} \ge 0$ whenever $B _ {0} \subseteq ℝ^{k}$ is nonempty and closed.

**Note.** Section 9.13 Minimum Distance Tests Under Homoskedasticity. Source passage: Ch_09/Ch_09.md, lines 418-440; manuscript p. 233-234.
