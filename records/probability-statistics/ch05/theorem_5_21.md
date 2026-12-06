[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.21

**Depends on:** Theorem 5.20, Definition A.20

**Regime.** Independent central chi-square variables with m and r degrees of freedom. No additional moment condition is stated.

**Delivers.** F distribution for their ratio after division by the respective degrees of freedom.

**Statement.**
**Theorem 5.21** Let $Q _ {m} \sim \chi _ {m}^{2}$ and $Q _ {r} \sim \chi _ {r}^{2}$ be independent. Then $\left(Q _ {m} / m\right) /\left(Q _ {r} / r\right) \sim F _ {m, r}$.

**Referenced equations:**

$$
    f(x \mid m, r)=\frac{\left(\frac{m}{r}\right)^{m / 2} x^{m / 2-1} \Gamma\left(\frac{m+r}{2}\right)}{\Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)\left(1+\frac{m}{r} x\right)^{(m+r) / 2}}, \quad x\gt0, \qquad (3.3)
$$

**Proof.**
Let $f _ {m}(u)$ be the $\chi _ {m}^{2}$ density. By a similar argument as in the proof of Theorem 5.20, $Q _ {m} / Q _ {r}$ has the density function

$$
    \begin{aligned}
    f _ {S}(s) & =𝔼\left[f _ {m}\left(s Q _ {r}\right) Q _ {r}\right] \cr
    & =\int _ {0}^{\infty} f _ {m}(s v) v f _ {r}(v) d v \cr
    & =\frac{1}{2^{(m+r) / 2} \Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)} \int _ {0}^{\infty}(s v)^{m / 2-1} e^{-s v / 2} v^{r / 2} e^{-v / 2} d v \cr
    & =\frac{s^{m / 2-1}}{2^{(m+r) / 2} \Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)} \int _ {0}^{\infty} v^{(m+r) / 2-1} e^{-(s+1) v / 2} d v \cr
    & =\frac{s^{m / 2-1}}{\Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)(1+s)^{(m+r) / 2}} \int _ {0}^{\infty} t^{(m+r) / 2-1} e^{-t} d t \cr
    & =\frac{s^{m / 2-1} \Gamma\left(\frac{m+r}{2}\right)}{\Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)(1+s)^{(m+r) / 2}} .
    \end{aligned}
$$

The fifth equality make the change-of variables $v=2 t /(1+s)$, and the sixth uses the Definition A.20. This is the density of $Q _ {m} / Q _ {r}$.

To obtain the density of $\left(Q _ {m} / m\right) /\left(Q _ {r} / r\right)$ we make the change-of-variables $x=s r / m$. Doing so, we obtain the density (3.3).

**Note (addendum).** Mathematical completion: Holds for all real $m \gt 0$ and $r \gt 0$ (`Definition (3.18 F distribution)`; Lütkepohl (2005, Definition (the t and F distributions)); `hansen_2022_econometrics :: Theorem 5.13`). Since $ℙ(Q _ {m} \gt 0) = ℙ(Q _ {r} \gt 0) = 1$, the ratio $S := Q _ {m}/Q _ {r}$ is almost surely strictly positive ($f _ {S}(s) = 0$ for $s \le 0$). For $s \gt 0$, independence $Q _ {m} \perp Q _ {r}$, the linear substitution $u = v w$ ($du = v\thinspace dw$ for fixed $v \gt 0$), and Tonelli's theorem on $(0, \infty)^{2}$ (Bass (2024, Theorem 11.3); `Theorem A.23`) directly establish $F _ {S}(s) = \int _ {0}^{\infty}\bigl(\int _ {0}^{sv}f _ {m}(u)\thinspace du\bigr)f _ {r}(v)\thinspace dv = \int _ {0}^{s}\bigl(\int _ {0}^{\infty}f _ {m}(wv)vf _ {r}(v)\thinspace dv\bigr)\thinspace dw = \int _ {0}^{s}𝔼[f _ {m}(wQ _ {r})Q _ {r}]\thinspace dw$, proving that $S$ has Lebesgue density $f _ {S}(s) = 𝔼[f _ {m}(s Q _ {r})Q _ {r}]$ on $(0, \infty)$ without needing global derivative domination near $s = 0$ when $0 \lt m \lt 2$ (equivalently, on any compact $[s _ {0}, s _ {1}] \subset (0, \infty)$, $f _ {m}(sQ _ {r})Q _ {r} \le C _ {s _ {0},s _ {1}}Q _ {r}^{m/2}$ with $𝔼[Q _ {r}^{m/2}] \lt \infty$, justifying local differentiation via `Theorem A.22` and `Theorem A.26`). Finally, for the omitted closing step, $X = (Q _ {m}/m)/(Q _ {r}/r) = (r/m)S$ on $(0, \infty)$ has inverse $s = (m/r)x$ and Jacobian $\vert ds/dx\vert = m/r$ (`Theorem 2.4`), so $f _ {X}(x) = \frac{m}{r}f _ {S}\bigl(\frac{m}{r}x\bigr) = \frac{(m/r)^{m/2}x^{m/2 - 1}\Gamma((m + r)/2)}{\Gamma(m/2)\Gamma(r/2)(1 + \frac{m}{r}x)^{(m + r)/2}}$ for $x \gt 0$ (moreover, if $T \sim t _ {r}$ in `Theorem 5.20`, then $T^{2} = (Z^{2}/1)/(Q/r) \sim F _ {1, r}$, and replacing $Q _ {m} \sim \chi _ {m}^{2}$ by an independent $Q _ {m}(\lambda) \sim \chi _ {m}^{2}(\lambda)$ in `Theorem 5.22` defines the noncentral $F _ {m, r}(\lambda)$ distribution).

**Note.** The dependence on Theorem 5.20 is on its proof, not on its statement: the first equality, $f _ {S}(s)=𝔼\left[f _ {m}(sQ _ {r})Q _ {r}\right]$, is not derived here but is obtained by the steps of that proof (condition on the denominator by the law of iterated expectations, then differentiate under the expectation). The chi-square densities $f _ {m}$ and $f _ {r}$ are those of Section 3.16. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 311-311; proof lines 622-637; manuscript p. 119.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L107-L116). Also: [`theorem_5_21_nat`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L118-L126)
