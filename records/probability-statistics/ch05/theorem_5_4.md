[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.4

**Depends on:** Definition 5.1, Definition A.20

**Regime.** Standard normal variable and any real r > 0. No additional moment condition is stated.

**Delivers.** Closed form for the rth absolute moment.

**Statement.**
**Theorem 5.4** If $Z \sim \mathrm{\nobreakspace N}(0,1)$ then for any $r\gt0$

$$
    𝔼\vert Z\vert^{r}=\frac{2^{r / 2}}{\sqrt{\pi}} \Gamma\left(\frac{r+1}{2}\right)
$$

where $\Gamma(t)$ is the gamma function (Definition A.20).

**Proof.**


$$
    \begin{aligned}
    𝔼\vert Z\vert^{r} & =\int _ {-\infty}^{\infty}\vert x\vert^{r} \frac{1}{\sqrt{2 \pi}} \exp \left(-x^{2} / 2\right) d x \cr
    & =\frac{\sqrt{2}}{\sqrt{\pi}} \int _ {0}^{\infty} x^{r} \exp \left(-x^{2} / 2\right) d x \cr
    & =\frac{2^{r / 2}}{\sqrt{\pi}} \int _ {0}^{\infty} u^{(r-1) / 2} \exp (-u) d t \cr
    & =\frac{2^{r / 2}}{\sqrt{\pi}} \Gamma\left(\frac{r+1}{2}\right) .
    \end{aligned}
$$

The third equality is the change-of-variables $u=x^{2} / 2$ and the final is Definition A.20.

**Note (printed slip).** The third line of the display in the proof prints the differential as $d t$. Read $d u$: after the change of variables $u=x^{2}/2$ the integral is $\int _ {0}^{\infty} u^{(r-1)/2} \exp(-u)\thinspace du$, which is $\Gamma\left(\frac{r+1}{2}\right)$ by Definition A.20.

**Note (addendum).** Mathematical completion: In the third line of the printed proof, the dummy differential is misprinted as $d t$ and should read $d u$. Explicitly, on $(0, \infty)$ the substitution $u = x^{2}/2$ ($x = (2u)^{1/2}$) is a smooth strictly increasing bijection onto $(0, \infty)$ with Jacobian $dx = (2u)^{-1/2}\thinspace du = 2^{-1/2}u^{-1/2}\thinspace du$, so $x^{r}\thinspace dx = 2^{(r-1)/2}u^{(r-1)/2}\thinspace du$; multiplying by $\sqrt{2}/\sqrt{\pi}$ yields $\frac{2^{r/2}}{\sqrt{\pi}}\int _ {0}^{\infty}u^{(r+1)/2 - 1}e^{-u}\thinspace du = \frac{2^{r/2}}{\sqrt{\pi}}\Gamma\bigl(\frac{r + 1}{2}\bigr)$ by `Definition A.20` (`hansen_2022_econometrics :: Theorem 5.1`). Crucially, $(r + 1)/2 \gt 0$ holds if and only if $r \gt -1$ (not merely $r \gt 0$), so the exact same formula establishes $𝔼\vert Z\vert^{r} \lt \infty$ for every real $r \gt -1$ (including $r = 0$ via $\Gamma(1/2) = \sqrt{\pi}$ in `Theorem A.28`), whereas for $r \le -1$ comparison on $(0, 1)$ gives $𝔼\vert Z\vert^{r} \ge 2\phi(1)\int _ {0}^{1}x^{r}\thinspace dx = +\infty$ (the univariate $k = 1$ threshold case of Kinal's OLS moment theorem in `hansen_2022_econometrics :: Theorem 5.5`).

**Note.** Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 52-58; proof lines 369-380; manuscript p. 114.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L144-L190). Also: [`theorem_5_4_of_neg_one_lt`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L192-L235), [`theorem_5_4_not_integrable_of_le_neg_one`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L237-L266)
