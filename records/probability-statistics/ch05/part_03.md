[Probability and Statistics: records](../README.md) / [`ch05`](../ch05.md) / part 3 of 3

### Theorem 5.19

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.18

**Regime.** Mean-zero normal vector with positive definite r by r covariance matrix A. No additional moment condition is stated.

**Delivers.** Central chi-square law for the covariance-standardized quadratic form.

**Statement.**
**Theorem 5.19** If $X \sim \mathrm{\nobreakspace N}(0, 𝑨)$ with $𝑨\gt0, r \times r$, then $X^{\prime} 𝑨^{-1} X \sim \chi _ {r}^{2}$.

**Proof.**
The fact that $𝑨\gt0$ means that we can write $𝑨=𝑪 𝑪^{\prime}$ where $𝑪$ is non-singular (see Section A.11). Then $𝑨^{-1}=𝑪^{-1 \prime} 𝑪^{-1}$ and by Theorem 5.15

$$
    Z=𝑪^{-1} X \sim \mathrm{\nobreakspace N}\left(0, 𝑪^{-1} 𝑨 𝑪^{-1 \prime}\right)=\mathrm{N}\left(0, 𝑪^{-1} 𝑪 𝑪^{\prime} 𝑪^{-1 \prime}\right)=\mathrm{N}\left(0, 𝑰 _ {r}\right) .
$$

Thus by Theorem 5.18

$$
    X^{\prime} 𝑨^{-1} X=X^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} X=Z^{\prime} Z \sim \chi _ {r}^{2}\left(\mu^{\ast \prime} \mu^{\ast}\right) .
$$

Since

$$
    \mu^{\ast \prime} \mu^{\ast}=\mu^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} \mu=\mu^{\prime} 𝑨^{-1} \mu=\lambda,
$$

this equals $\chi _ {r}^{2}(\lambda)$ as claimed.

**Note (printed slip).** The last display of the proof prints $Z^{\prime}Z \sim \chi _ {r}^{2}(\mu^{\ast\prime}\mu^{\ast})$, and the proof closes with “Since $\mu^{\ast\prime}\mu^{\ast}=\mu^{\prime}𝑪^{-1\prime}𝑪^{-1}\mu=\mu^{\prime}𝑨^{-1}\mu=\lambda$, this equals $\chi _ {r}^{2}(\lambda)$ as claimed”. These lines repeat the end of the proof of Theorem 5.23. Here $X$ has mean zero, and $\mu$, $\mu^{\ast}$ and $\lambda$ are not defined. Read $X^{\prime}𝑨^{-1}X=Z^{\prime}Z \sim \chi _ {r}^{2}$, which follows from Theorem 5.18 because $Z \sim \mathrm{N}(0,𝑰 _ {r})$; the proof ends there.

**Note (addendum).** Mathematical completion: Requires integer $r \ge 1$ and symmetric positive definite $𝑨 \in ℝ^{r \times r}$ ($𝑨' = 𝑨$, $𝑨 \gt 0$), which by Horn and Johnson (2012, Theorem 7.2.6) and Horn and Johnson (2012, Corollary 7.1.7) guarantees a nonsingular square factor $𝑪 = 𝑨^{1/2}$ satisfying $𝑨 = 𝑪𝑪'$ and $𝑨^{-1} = (𝑪')^{-1}𝑪^{-1} \gt 0$. With the copy-paste slip from `Theorem 5.23` at the end of the printed proof corrected, $Z = 𝑪^{-1}X \sim \mathrm{N}(𝟎, 𝑰 _ {r})$ and `Theorem 5.18` directly yield $X'𝑨^{-1}X = Z'Z \sim \chi _ {r}^{2}$ (`hansen_2022_econometrics :: Theorem 5.3`). Three foundational extensions of `Theorem 5.18`–`Theorem 5.19` govern normal regression inference (`hansen_2022_econometrics :: Theorem 5.7`, `hansen_2022_econometrics :: Theorem 5.13`): (1) *Symmetric idempotent quadratic-form characterization* (Gupta and Nagar (1999, Corollary 7.8.1.1); Lütkepohl (2005, Proposition B.3)): For $Z \sim \mathrm{N}(𝟎, 𝑰 _ {m})$ and symmetric $𝑷 \in ℝ^{m \times m}$, $Z'𝑷Z \sim \chi _ {r}^{2}$ ($r \ge 1$) **if and only if** $𝑷^{2} = 𝑷$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits(𝑷) = r$ (Magnus and Neudecker (2019, Theorem 1.21); `hansen_2022_econometrics :: Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`). Indeed, by the real spectral theorem (Horn and Johnson (2012, Theorem 4.1.5)), $𝑷 = 𝑸\mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {m})𝑸'$ with $𝑸'𝑸 = 𝑰 _ {m}$, so $U = 𝑸'Z \sim \mathrm{N}(𝟎, 𝑰 _ {m})$ (`Theorem 5.15`) gives $Z'𝑷Z = \sum _ {j=1}^{m}\lambda _ {j}U _ {j}^{2}$ with MGF $\prod _ {j=1}^{m}(1 - 2\lambda _ {j}t)^{-1/2}$ for $\vert t\vert$ small; if $𝑷^{2} = 𝑷$ of trace $r$, its eigenvalues are $r$ ones and $m - r$ zeros so $Z'𝑷Z = \sum _ {j=1}^{r}U _ {j}^{2} \sim \chi _ {r}^{2}$ by `Theorem 5.18`, whereas conversely $\prod _ {j=1}^{m}(1 - 2\lambda _ {j}t) = (1 - 2t)^{r}$ forces $r$ eigenvalues $\lambda _ {j} = 1$ and $m - r$ eigenvalues $\lambda _ {j} = 0$, hence $𝑷^{2} = 𝑷$ (for $X \sim \mathrm{N}(𝟎, \boldsymbol{\Sigma})$ with $\boldsymbol{\Sigma} \ge 0$, $X'𝑴X \sim \chi _ {r}^{2} \iff \boldsymbol{\Sigma}^{1/2}𝑴\boldsymbol{\Sigma}^{1/2}$ is idempotent of trace $r$; in particular $X'\boldsymbol{\Sigma}^{+}X \sim \chi _ {\mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Sigma})}^{2}$ by Magnus and Neudecker (2019, Theorem 2.5)). (2) *Linear-quadratic and Craig–Sakamoto independence* (Gupta and Nagar (1999, Corollary 7.8.5.1); Gupta and Nagar (1999, Theorem 7.8.5)): For $Z \sim \mathrm{N}(𝟎, 𝑰 _ {m})$, $𝑩 \in ℝ^{p \times m}$, and symmetric $𝑴, 𝑵 \in ℝ^{m \times m}$, $𝑩Z \perp Z'𝑴Z \iff 𝑩𝑴 = 𝟎$, and $Z'𝑴Z \perp Z'𝑵Z \iff 𝑴𝑵 = 𝟎$ (under $X \sim \mathrm{N}(𝟎, \boldsymbol{\Sigma})$ with $\boldsymbol{\Sigma} \gt 0$: $𝑩\boldsymbol{\Sigma}𝑴 = 𝟎$ and $𝑴\boldsymbol{\Sigma}𝑵 = 𝟎$). Sufficiency follows because $𝑩𝑴 = 𝟎$ (resp. $𝑴𝑵 = 𝟎$) gives $\mathop{\mathrm{cov}}\nolimits(𝑩Z, 𝑴Z) = 𝑩𝑴 = 𝟎$ (resp. $\mathop{\mathrm{cov}}\nolimits(𝑴Z, 𝑵Z) = 𝑴𝑵 = 𝟎$), hence $𝑩Z \perp 𝑴Z$ (resp. $𝑴Z \perp 𝑵Z$) by `Theorem 5.13`, and writing $𝑴 = 𝑸 _ {1}\boldsymbol{\Lambda} _ {1}𝑸 _ {1}'$ ($\boldsymbol{\Lambda} _ {1}$ invertible diagonal of nonzero eigenvalues) expresses $Z'𝑴Z = (𝑴Z)'𝑸 _ {1}\boldsymbol{\Lambda} _ {1}^{-1}𝑸 _ {1}'(𝑴Z)$ as a measurable function of $𝑴Z$; conversely, if $𝑩Z \perp Z'𝑴Z$, then for every $v \in ℝ^{p}$ and $b = 𝑩'v$, factoring the joint MGF $𝔼[\exp(sb'Z + tZ'𝑴Z)] = \det(𝑰 _ {m} - 2t𝑴)^{-1/2}\exp\bigl(\frac{1}{2}s^{2}b'(𝑰 _ {m} - 2t𝑴)^{-1}b\bigr) = \exp(\frac{1}{2}s^{2}b'b)\det(𝑰 _ {m} - 2t𝑴)^{-1/2}$ near $(0, 0)$ forces $b'(𝑰 _ {m} - 2t𝑴)^{-1}b \equiv b'b$, whose second $t$-derivative at ${0}$ gives $4\Vert 𝑴b\Vert^{2} = 0$, i.e. $𝑩𝑴 = 𝟎$ (and for $𝑴, 𝑵 \ge 0$, factoring $\det(𝑰 _ {m} - 2s𝑴 - 2t𝑵) = \det(𝑰 _ {m} - 2s𝑴)\det(𝑰 _ {m} - 2t𝑵)$ and extracting the $s t$ coefficient of $-\frac{1}{2}\log\det$ gives $2\mathop{\mathrm{tr}}\nolimits(𝑴𝑵) = 2\Vert 𝑴^{1/2}𝑵^{1/2}\Vert _ {F}^{2} = 0$, so $𝑴𝑵 = 𝟎$, extended to general symmetric $𝑴, 𝑵$ in Gupta and Nagar (1999, Theorem 7.8.5)). (3) *Cochran's theorem* (Gupta and Nagar (1999, Theorem 7.8.7)): For symmetric $𝑴 _ {1}, \dots, 𝑴 _ {k} \in ℝ^{m \times m}$ with $\sum _ {j=1}^{k}𝑴 _ {j} = 𝑰 _ {m}$, the quadratic forms $Z'𝑴 _ {j}Z \sim \chi _ {r _ {j}}^{2}$ are mutually independent if and only if $\sum _ {j=1}^{k}\mathop{\mathrm{rank}}\nolimits(𝑴 _ {j}) = m$ (equivalently $𝑴 _ {j}^{2} = 𝑴 _ {j}$ and $𝑴 _ {i}𝑴 _ {j} = 𝟎$ for all $i \ne j$).

**Note.** The proof cites Section A.11 for the factorization of A. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 307-307; proof lines 577-595; manuscript p. 119.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (5) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L64-L71). Also: [`theorem_5_19_hasLaw`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L73-L84)

---

### Theorem 5.20

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function), Theorem 4.13, Theorem A.28

**Regime.** Independent standard normal Z and chi-square Q with r degrees of freedom. No additional moment condition is stated.

**Delivers.** Student t law with r degrees of freedom for the standardized ratio.

**Statement.**
**Theorem 5.20** Let $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $Q \sim \chi _ {r}^{2}$ be independent. Then $T=Z / \sqrt{Q / r} \sim t _ {r}$.

**Referenced equations:**

$$
    f(x \mid r)=\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}, \quad-\infty\lt x\lt\infty, \qquad (3.1)
$$

**Proof.**
Using the law of iterated expectations (Theorem 4.13) the distribution of $Z / \sqrt{Q / r}$ is

$$
    \begin{aligned}
    F(x) & =ℙ\left[\frac{Z}{\sqrt{Q / r}} \leq x\right] \cr
    & =𝔼\left[\mathbb{1}\left\lbrace Z \leq x \sqrt{\frac{Q}{r}}\right\rbrace\right] \cr
    & =𝔼\left[ℙ\left[\left.Z \leq x \sqrt{\frac{Q}{r}} \right\rvert\thinspace Q\right]\right] \cr
    & =𝔼\left[\Phi\left(x \sqrt{\frac{Q}{r}}\right)\right] .
    \end{aligned}
$$

The density is the derivative

$$
    \begin{aligned}
    f(x) & =\frac{d}{d x} 𝔼\left[\Phi\left(x \sqrt{\frac{Q}{r}}\right)\right] \cr
    & =𝔼\left[\frac{d}{d x} \Phi\left(x \sqrt{\frac{Q}{r}}\right)\right] \cr
    & =𝔼\left[\phi\left(x \sqrt{\frac{Q}{r}}\right) \sqrt{\frac{Q}{r}}\right] \cr
    & =\int _ {0}^{\infty}\left(\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{q x^{2}}{2 r}\right)\right) \sqrt{\frac{q}{r}}\left(\frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q / 2)\right) d q \cr
    & =\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}
    \end{aligned}
$$

using Theorem A.28.3. This is the student $t$ density (3.1).

**Note (addendum).** Mathematical completion: Holds for every real $r \gt 0$ (`Definition (3.14 Student t distribution)`, `Definition (3.16 chi-square distribution)`; Lütkepohl (2005, Definition (the t and F distributions)); `hansen_2022_econometrics :: Theorem 5.3`; `hansen_2022_econometrics :: Theorem 5.8`). Because $Q \sim \chi _ {r}^{2}$ has Lebesgue density supported on $(0, \infty)$, $ℙ(Q \gt 0) = 1$, so $T = Z/\sqrt{Q/r}$ is almost surely well-defined and $\lbrace Z/\sqrt{Q/r} \le x\rbrace = \lbrace Z \le x\sqrt{Q/r}\rbrace$ up to a $ℙ$-null set; independence $Z \perp Q$ and Tonelli's theorem (Bass (2024, Theorem 11.3); `Theorem A.23`) evaluate $ℙ(Z \le x\sqrt{Q/r} \mid Q) = \Phi(x\sqrt{Q/r})$ almost surely. To justify differentiating under the expectation sign in $\frac{d}{dx}𝔼[\Phi(x\sqrt{Q/r})] = 𝔼[\phi(x\sqrt{Q/r})\sqrt{Q/r}]$ (`Theorem A.22`), note that $0 \lt \phi(u) \le (2\pi)^{-1/2}$ for all $u \in ℝ$ gives the uniform $x$-independent dominating envelope $\vert\phi(x\sqrt{Q/r})\sqrt{Q/r}\vert \le (2\pi r)^{-1/2}Q^{1/2}$, which lies in $ℒ^{1}(ℙ)$ since $𝔼[Q^{1/2}] = \frac{\sqrt{2}\Gamma((r + 1)/2)}{\Gamma(r/2)} \lt \infty$ for all $r \gt 0$; the Mean Value Theorem and Dominated Convergence (`Theorem A.26`) therefore validate the interchange at every $x \in ℝ$, and applying item 3 of `Theorem A.28` with rate $\beta = \frac{1}{2}(1 + x^{2}/r) \gt 0$ and shape $(r + 1)/2 \gt 0$ yields (3.1) (for the multivariate Hotelling $T^{2}$ generalization, see `hansen_2022_econometrics :: Definition (11.17 Hotelling T-squared statistic)` and `hansen_2022_econometrics :: Theorem 11.11`).

**Note.** The chi-square law is introduced in Section 3.16. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 309-309; proof lines 597-620; manuscript p. 119.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L86-L95). Also: [`theorem_5_20_nat`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L97-L105)

---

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

---

### Theorem 5.22

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.13, Theorem 5.18

**Regime.** r-dimensional normal vector with mean μ and identity covariance. No additional moment condition is stated.

**Delivers.** Noncentral chi-square law for the squared norm, with noncentrality equal to the squared norm of μ.

**Statement.**
**Theorem 5.22** If $X \sim \mathrm{\nobreakspace N}\left(\mu, 𝑰 _ {r}\right)$ then $X^{\prime} X \sim \chi _ {r}^{2}(\lambda)$ where $\lambda=\mu^{\prime} \mu$.

**Referenced equations:**

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

$$
    \begin{aligned}
    \int _ {0}^{\infty} \exp (t q) f(q) d q & =\int _ {0}^{\infty} \exp (t q) \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q / 2) d q \cr
    & =\int _ {0}^{\infty} \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q(1 / 2-t)) d q \cr
    & =\frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}}(1 / 2-t)^{-r / 2} \Gamma\left(\frac{r}{2}\right) \cr
    & =(1-2 t)^{-r / 2}, \qquad (3.6)
    \end{aligned}
$$

**Proof.**
As in the proof of Theorem 5.18 we verify that the MGF of $Q=X^{\prime} X$ when $X \sim\mathrm{N}\left(\mu, 𝑰 _ {r}\right)$ is equal to the MGF of the density function (3.4).

First, we calculate the MGF of $Q=X^{\prime} X$ when $X \sim \mathrm{\nobreakspace N}\left(\mu, 𝑰 _ {r}\right)$. Construct an orthonormal $r \times r$ matrix $𝑯=\left[𝒉 _ {1}, 𝑯 _ {2}\right]$ whose first column equals $𝒉 _ {1}=\mu\left(\mu^{\prime} \mu\right)^{-1 / 2}$. Note that $𝒉 _ {1}^{\prime} \mu=\lambda^{1 / 2}$ and $𝑯 _ {2}^{\prime} \mu=𝟎$. Define $Z=𝑯^{\prime} X \sim \mathrm{\nobreakspace N}\left(\mu^{\ast}, 𝑰 _ {q}\right)$ where

$$
    \boldsymbol{\mu}^{\ast}=𝑯^{\prime} \boldsymbol{\mu}=\binom{𝒉 _ {1}^{\prime} \mu}{𝑯 _ {2}^{\prime} \mu}=\binom{\lambda^{1 / 2}}{0} \begin{gathered}
    1 \cr
    r-1
    \end{gathered} .
$$

It follows that $Q=X^{\prime} X=Z^{\prime} Z=Z _ {1}^{2}+Z _ {2}^{\prime} Z _ {2}$ where $Z _ {1} \sim \mathrm{\nobreakspace N}\left(\lambda^{1 / 2}, 1\right)$ and $Z _ {2} \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {r-1}\right)$ are independent. Notice that $Z _ {2}^{\prime} Z _ {2} \sim \chi _ {r-1}^{2}$ so has MGF $(1-2 t)^{-(r-1) / 2}$ by (3.6). The MGF of $Z _ {1}^{2}$ is

$$
    \begin{aligned}
    𝔼\left[\exp \left(t Z _ {1}^{2}\right)\right] & =\int _ {-\infty}^{\infty} \exp \left(t x^{2}\right) \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}(x-\sqrt{\lambda})^{2}\right) d x \cr
    & =\int _ {-\infty}^{\infty} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}\left(x^{2}(1-2 t)-2 x \sqrt{\lambda}+\lambda\right)\right) d x \cr
    & =(1-2 t)^{-1 / 2} \exp \left(-\frac{\lambda}{2}\right) \int _ {-\infty}^{\infty} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}\left(u^{2}-2 u \sqrt{\frac{\lambda}{1-2 t}}\right)\right) d u \cr
    & =(1-2 t)^{-1 / 2} \exp \left(-\frac{\lambda t}{1-2 t}\right) \int _ {-\infty}^{\infty} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}\left(u-\sqrt{\frac{\lambda}{1-2 t}}\right)^{2}\right) d u \cr
    & =(1-2 t)^{-1 / 2} \exp \left(-\frac{\lambda t}{1-2 t}\right)
    \end{aligned}
$$

where the third equality uses the change of variables $u=(1-2 t)^{1 / 2} x$. Thus the MGF of $Q=Z _ {1}^{2}+Z _ {2}^{\prime} Z _ {2}$ is

$$
    \begin{aligned}
    𝔼[\exp (t Q)] & =𝔼\left[\exp \left(t\left(Z _ {1}^{2}+Z _ {2}^{\prime} Z _ {2}\right)\right)\right] \cr
    & =𝔼\left[\exp \left(t Z _ {1}^{2}\right)\right] 𝔼\left[\exp \left(t Z _ {2}^{\prime} Z _ {2}\right)\right] \cr
    & =(1-2 t)^{-r / 2} \exp \left(-\frac{\lambda t}{1-2 t}\right) . \qquad (5.3)
    \end{aligned}
$$

Second, we calculate the MGF of (3.4). It equals

$$
    \begin{aligned}
    & \int _ {0}^{\infty} \exp (t x) \sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \int _ {0}^{\infty} \exp (t x) f _ {r+2 i}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i}(1-2 t)^{-(r+2 i) / 2} \cr
    & =e^{-\lambda / 2}(1-2 t)^{-r / 2} \sum _ {i=0}^{\infty} \frac{1}{i!}\left(\frac{\lambda}{2(1-2 t)}\right)^{i} \cr
    & =e^{-\lambda / 2}(1-2 t)^{-r / 2} \exp \left(\frac{\lambda}{2(1-2 t)}\right) \cr
    & =(1-2 t)^{-r / 2} \exp \left(\frac{\lambda t}{1-2 t}\right) \qquad (5.4)
    \end{aligned}
$$

where the second equality uses (3.6), and the fourth uses the definition of the exponential function. We can see that (5.3) equals (5.4), verifying that (3.4) is the density of $Q$ as stated.

**Note (printed slip).** The proof defines $Z=𝑯^{\prime}X \sim \mathrm{N}(\mu^{\ast},𝑰 _ {q})$. Read $𝑰 _ {r}$: $𝑯$ is an orthonormal $r \times r$ matrix, and no $q$ appears in the theorem.

**Note (printed slip).** In the calculation of the MGF of $Z _ {1}^{2}$ the fourth and fifth lines print the factor $\exp\left(-\frac{\lambda t}{1-2t}\right)$, and (5.3) prints the same factor. The minus sign is wrong: completing the square gives $\exp\left(-\frac{\lambda}{2}\right)\exp\left(\frac{\lambda}{2(1-2t)}\right)=\exp\left(\frac{\lambda t}{1-2t}\right)$. Read $\exp\left(\frac{\lambda t}{1-2t}\right)$ in all three places. Then (5.3) is $(1-2t)^{-r/2}\exp\left(\frac{\lambda t}{1-2t}\right)$, which is what (5.4) prints, and the closing claim that (5.3) equals (5.4) holds; as printed the two expressions differ in the sign of the exponent.

**Note (addendum).** Mathematical completion: With the printed slips in the proof corrected ($\mathrm{N}(\mu^{\ast}, 𝑰 _ {q}) \mapsto \mathrm{N}(\mu^{\ast}, 𝑰 _ {r})$, and $\exp\bigl(-\frac{\lambda t}{1 - 2t}\bigr) \mapsto \exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$ in the fourth and fifth lines of the $𝔼[\exp(tZ _ {1}^{2})]$ display and in (5.3), since completing the square gives $-\frac{\lambda}{2} + \frac{\lambda}{2(1 - 2t)} = +\frac{\lambda t}{1 - 2t}$ matching (5.4)), four analytical steps and edge cases complete the proof for every integer $r \ge 1$ (`Definition (3.19 non-central chi-square distribution)`; Gupta and Nagar (1999, Theorem 7.8.1); Lütkepohl (2005, Definition (the noncentral chi-square and F distributions))): (1) *Case* $\mu = 𝟎$ ($\lambda = 0$): Forming $𝒉 _ {1} = \mu(\mu'\mu)^{-1/2}$ divides by zero when $\mu = 𝟎$; at $\mu = 𝟎$, `Theorem 5.18` directly gives $X'X \sim \chi _ {r}^{2} = \chi _ {r}^{2}(0)$ (matching (3.4) at $\lambda = 0$ under $0^{0} = 1$, where only $i = 0$ survives; `Result (3.19 central chi-square special case)`). (2) *Case* $r = 1$ *vs.* $r \ge 2$: When $r = 1$ and $\mu _ {1} \ne 0$, the $(r - 1)$-dimensional block $Z _ {2}$ is empty, and setting $Z _ {1} = \mathop{\mathrm{sgn}}\nolimits(\mu _ {1})X _ {1} \sim \mathrm{N}(\sqrt{\lambda}, 1)$ directly gives $Q = Z _ {1}^{2}$ with MGF $(1 - 2t)^{-1/2}\exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$; for $r \ge 2$ and $\mu \ne 𝟎$, extending $𝒉 _ {1} = \mu/\Vert\mu\Vert$ to an orthogonal matrix $𝑯 = [𝒉 _ {1}, 𝑯 _ {2}] \in ℝ^{r \times r}$ yields $Z = 𝑯'X \sim \mathrm{N}(\mu^{\ast}, 𝑰 _ {r})$ by `Theorem 5.15` with $Z _ {1} \perp Z _ {2}$ by `Theorem 5.13`. (3) *MGF domain* $t \lt 1/2$: Both the substitution $u = (1 - 2t)^{1/2}x$ and the series evaluation $\sum _ {i=0}^{\infty}\frac{1}{i!}\bigl(\frac{\lambda}{2(1 - 2t)}\bigr)^{i} = \exp\bigl(\frac{\lambda}{2(1 - 2t)}\bigr)$ require $t \lt 1/2$ ($1 - 2t \gt 0$; for $t \ge 1/2$ the MGF is $+\infty$). (4) *Tonelli interchange and Poisson-mixture structure*: Interchanging $\int _ {0}^{\infty}$ and $\sum _ {i=0}^{\infty}$ in (5.4) is justified by Tonelli's theorem for series of nonnegative measurable functions (Bass (2024, Theorem 11.3); equivalently `Theorem A.25` applied to the increasing partial sums), and equality of finite MGFs on $(-1/2, 1/2)$ yields $Q \sim \chi _ {r}^{2}(\lambda)$ by `Result (2.23 MGF characterizes the distribution)`. Conceptually, (3.4) represents $\chi _ {r}^{2}(\lambda)$ as a hierarchical **Poisson mixture of central chi-squares**: drawing $N \sim \mathrm{Poisson}(\lambda/2)$ with $ℙ(N = i) = e^{-\lambda/2}\frac{(\lambda/2)^{i}}{i!}$ and $Q \mid N = i \sim \chi _ {r + 2i}^{2}$ gives $𝔼[e^{tQ}] = 𝔼[(1 - 2t)^{-(r + 2N)/2}] = (1 - 2t)^{-r/2}\exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$, $𝔼[Q] = 𝔼[r + 2N] = r + \lambda$, and $\mathop{\mathrm{var}}\nolimits[Q] = 𝔼[2(r + 2N)] + \mathop{\mathrm{var}}\nolimits[r + 2N] = 2r + 4\lambda$ (`hansen_2022_econometrics :: Definition (28.32 non-central chi-square density expansion)`, `hansen_2022_econometrics :: Theorem 28.10`, `hansen_2022_econometrics :: Theorem 28.12`, `hansen_2022_econometrics :: Theorem 28.16`).

**Note.** Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 313-313; proof lines 639-685; manuscript p. 119.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L150-L168). Also: [`theorem_5_22_density`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L170-L181), [`theorem_5_22_part_a`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L128-L134), [`theorem_5_22_part_b`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L136-L148)

---

### Theorem 5.23

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.22

**Regime.** Normal vector with mean μ and positive definite r by r covariance A. No additional moment condition is stated.

**Delivers.** Noncentral chi-square law and noncentrality parameter for the covariance-standardized quadratic form.

**Statement.**
**Theorem 5.23** If $X \sim \mathrm{\nobreakspace N}(\mu, 𝑨)$ with $𝑨\gt0, r \times r$, then $X^{\prime} 𝑨^{-1} X \sim \chi _ {r}^{2}(\lambda)$ where $\lambda=\mu^{\prime} 𝑨^{-1} \mu$.

**Proof.**
The fact that $𝑨\gt0$ means that we can write $𝑨=𝑪 𝑪^{\prime}$ where $𝑪$ is non-singular (see Section A.11). Then $𝑨^{-1}=𝑪^{-1 \prime} 𝑪^{-1}$ and by Theorem 5.15

$$
    Y=𝑪^{-1} X \sim \mathrm{\nobreakspace N}\left(𝑪^{-1} \mu, 𝑪^{-1} 𝑨 𝑪^{-1 \prime}\right)=\mathrm{N}\left(𝑪^{-1} \mu, 𝑪^{-1} 𝑪 𝑪^{\prime} 𝑪^{-1 \prime}\right)=\mathrm{N}\left(\mu^{\ast}, 𝑰 _ {r}\right)
$$

where $\mu^{\ast}=𝑪^{-1} \mu$. Thus by Theorem 5.22

$$
    X^{\prime} 𝑨^{-1} X=X^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} X=Y^{\prime} Y \sim \chi _ {r}^{2}\left(\mu^{\ast \prime} \mu^{\ast}\right) .
$$

Since

$$
    \mu^{\ast \prime} \mu^{\ast}=\mu^{\prime} 𝑪^{-1 \prime} 𝑪^{-1} \mu=\mu^{\prime} 𝑨^{-1} \mu=\lambda,
$$

this equals $\chi _ {r}^{2}(\lambda)$ as claimed.

**Note (addendum).** Mathematical completion: Requires integer $r \ge 1$ and symmetric positive definite $𝑨 \in ℝ^{r \times r}$ ($𝑨' = 𝑨$, $𝑨 \gt 0$), ensuring by Horn and Johnson (2012, Theorem 7.2.6) and Horn and Johnson (2012, Corollary 7.1.7) a nonsingular square factor $𝑪 = 𝑨^{1/2}$ with $𝑨 = 𝑪𝑪'$ and $𝑨^{-1} = (𝑪')^{-1}𝑪^{-1} \gt 0$, so $\lambda = \mu'𝑨^{-1}\mu = \Vert 𝑪^{-1}\mu\Vert^{2} \ge 0$ (`hansen_2022_econometrics :: Theorem 5.3`, reducing to `Theorem 5.19` when $\mu = 𝟎$). More generally (Gupta and Nagar (1999, Theorem 7.8.1); Gupta and Nagar (1999, Corollary 7.8.1.1)), if $Z \sim \mathrm{N}(\boldsymbol{\mu}, 𝑰 _ {m})$ and $𝑷 \in ℝ^{m \times m}$ is symmetric, then $Z'𝑷Z \sim \chi _ {k}^{2}(\delta)$ ($k \ge 1$) **if and only if** $𝑷^{2} = 𝑷$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits(𝑷) = k$, with noncentrality parameter $\delta = \boldsymbol{\mu}'𝑷\boldsymbol{\mu} = \Vert 𝑷\boldsymbol{\mu}\Vert^{2} \ge 0$: for sufficiency, orthogonal diagonalization $𝑷 = 𝑸\mathop{\mathrm{diag}}\nolimits(𝑰 _ {k}, 𝟎)𝑸'$ (Horn and Johnson (2012, Theorem 4.1.5)) maps $Z$ to $U = 𝑸'Z \sim \mathrm{N}(𝑸'\boldsymbol{\mu}, 𝑰 _ {m})$ (`Theorem 5.15`) whose leading $k$-subvector $U _ {(1)} = 𝑸 _ {1}'Z \sim \mathrm{N}(𝑸 _ {1}'\boldsymbol{\mu}, 𝑰 _ {k})$ satisfies $Z'𝑷Z = U _ {(1)}'U _ {(1)} \sim \chi _ {k}^{2}(\boldsymbol{\mu}'𝑸 _ {1}𝑸 _ {1}'\boldsymbol{\mu}) = \chi _ {k}^{2}(\boldsymbol{\mu}'𝑷\boldsymbol{\mu})$ by `Theorem 5.22` (and for $X \sim \mathrm{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with $\boldsymbol{\Sigma} \gt 0$ and symmetric $𝑴$, $X'𝑴X \sim \chi _ {k}^{2}(\boldsymbol{\mu}'𝑴\boldsymbol{\mu}) \iff 𝑴\boldsymbol{\Sigma}𝑴 = 𝑴$ and $\mathop{\mathrm{tr}}\nolimits(𝑴\boldsymbol{\Sigma}) = k$; cf. `hansen_2022_econometrics :: Theorem 28.16`).

**Note.** Section A.11 is cited for factoring a positive definite matrix. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 315-315; proof lines 687-705; manuscript p. 119.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L183-L198)

---

### Theorem 5.24

**Depends on:** Definition 5.2, Theorem 5.20, Theorem 5.18

**Regime.** Independent normal numerator and denominator, as stated. The proof uses standard normals. No additional moment condition is stated.

**Delivers.** Cauchy distribution for the ratio under the standard-normal specification used in the proof.

**Statement.**
**Theorem 5.24** If $T=Z _ {1} / Z _ {2}$ where $Z _ {1}$ and $Z _ {2}$ are independent normal random variables, then $T \sim$ Cauchy.

**Proof.**
The result for the Cauchy distribution follows from Theorem 5.20 because the Cauchy is the special case of the $t$ with $r=1$, and the distributions of $Z _ {1} / Z _ {2}$ and $Z _ {1} /\left\vert Z _ {2}\right\vert$ are the same by symmetry.

**Note (addendum).** The statement says “independent normal random variables”. The argument given for it applies Theorem 5.20 with $r=1$, which needs $Z _ {1} \sim \mathrm{N}(0,1)$ and $Z _ {2}^{2} \sim \chi _ {1}^{2}$, that is $Z _ {2} \sim \mathrm{N}(0,1)$. Read “independent standard normal random variables”. If a mean is not zero the ratio is not Cauchy, and with zero means but different variances it is a Cauchy variable multiplied by the ratio of the standard deviations.

**Note (addendum).** Mathematical completion: Requires $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$ to be independent *standard* normal random variables (more generally, independent $\mathrm{N}(0, \sigma^{2})$ variables with equal scale ${\sigma \gt 0}$, since $(\sigma Z _ {1})/(\sigma Z _ {2}) = Z _ {1}/Z _ {2}$, whereas unequal scales $\sigma _ {1} \ne \sigma _ {2}$ yield $(\sigma _ {1}/\sigma _ {2})\thinspace\mathrm{Cauchy}$ and nonzero means yield a noncentral ratio distribution). For independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$, continuity gives $ℙ(Z _ {2} = 0) = 0$, so $Z _ {1}/Z _ {2}$ and $Z _ {1}/\vert Z _ {2}\vert$ are almost surely well-defined. To supply the exact symmetry proof that $Z _ {1}/Z _ {2} \stackrel{d}{=} Z _ {1}/\vert Z _ {2}\vert$: for every $x \in ℝ$, decomposing over $\lbrace Z _ {2} \gt 0\rbrace$ and $\lbrace Z _ {2} \lt 0\rbrace$ and using $Z _ {1} \perp Z _ {2}$ together with $-Z _ {1} \stackrel{d}{=} Z _ {1}$ (`Result (5.2 standard normal symmetry)`) yields $ℙ(Z _ {1}/Z _ {2} \le x)$ ${} = ℙ(Z _ {1}/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \gt 0) + ℙ((-Z _ {1})/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \lt 0)$ ${} = ℙ(Z _ {1}/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \gt 0) + ℙ(Z _ {1}/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \lt 0)$ ${} = ℙ(Z _ {1}/\vert Z _ {2}\vert \le x)$. Since $Q := Z _ {2}^{2} \sim \chi _ {1}^{2}$ (`Theorem 5.18` at $r = 1$) is independent of $Z _ {1}$ and $\sqrt{Q/1} = \vert Z _ {2}\vert$, `Theorem 5.20` at $r = 1$ gives $Z _ {1}/\vert Z _ {2}\vert \sim t _ {1}$, whose density (3.1) simplifies via items 4 and 5 of `Theorem A.28` ($\Gamma(1) = 1$, $\Gamma(1/2) = \sqrt{\pi}$) to $\frac{1}{\pi(1 + x^{2})}$, the standard Cauchy density (`Definition (3.13 Cauchy distribution)`).

**Note.** The paragraph immediately after the theorem uses the one-degree-of-freedom t distribution and symmetry. The standard Cauchy density appears in Section 3.13. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 317-317; proof lines 320-320; manuscript p. 119.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L269-L340)

---

### Definition (5.10 Hermite polynomials)

**Depends on:** Definition 5.1

**Statement.**
The $j^{t h}$ Hermite polynomial is defined as

$$
    H e _ {j}(x)=(-1)^{j} \frac{\phi^{(j)}(x)}{\phi(x)} .
$$

An explicit formula is

$$
    H e _ {j}(x)=j!\sum _ {m=0}^{\lfloor j / 2\rfloor} \frac{(-1)^{m}}{m!(j-2 m)!} \frac{x^{j-2 m}}{2^{m}} .
$$

The first Hermite polynomials are

$$
    \begin{aligned}
    & H e _ {0}(x)=1 \cr
    & H e _ {1}(x)=x \cr
    & H e _ {2}(x)=x^{2}-1 \cr
    & H e _ {3}(x)=x^{3}-3 x \cr
    & H e _ {4}(x)=x^{4}-6 x^{2}+3 \cr
    & H e _ {5}(x)=x^{5}-10 x^{3}+15 x \cr
    & H e _ {6}(x)=x^{6}-15 x^{4}+45 x^{2}-15 .
    \end{aligned}
$$

An alternative scaling used in physics is

$$
    H _ {j}(x)=2^{j / 2} H e _ {j}(\sqrt{2} x) .
$$

**Note (addendum).** Mathematical completion: Because $\phi(x) \gt 0$ and $\phi$ is entire real-analytic on $ℝ$, the Rodrigues ratio $He _ {j}(x) = (-1)^{j}\phi^{(j)}(x)/\phi(x)$ is well-defined for every integer $j \ge 0$ and $x \in ℝ$ (Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1)). To prove the unproved claim that this Rodrigues ratio equals the displayed explicit polynomial sum, observe that for all $(x, t) \in ℝ^{2}$, $\frac{\phi(x - t)}{\phi(x)} = \exp\bigl(\frac{x^{2} - (x - t)^{2}}{2}\bigr) = \exp(xt - t^{2}/2) = \bigl(\sum _ {r=0}^{\infty}\frac{(xt)^{r}}{r!}\bigr)\bigl(\sum _ {m=0}^{\infty}\frac{(-t^{2}/2)^{m}}{m!}\bigr)$; expanding the entire function $t \mapsto \phi(x - t)/\phi(x)$ in its Taylor series $\sum _ {j=0}^{\infty}(-1)^{j}\frac{\phi^{(j)}(x)}{\phi(x)}\frac{t^{j}}{j!} = \sum _ {j=0}^{\infty}He _ {j}(x)\frac{t^{j}}{j!}$ around $t = 0$ and equating coefficients of $t^{j}/j!$ against the absolutely convergent Cauchy product ($r + 2m = j$, $0 \le m \le \lfloor j/2 \rfloor$) yields $He _ {j}(x) = j!\sum _ {m=0}^{\lfloor j/2 \rfloor}\frac{(-1)^{m}}{m!(j - 2m)!}\frac{x^{j - 2m}}{2^{m}}$, a monic polynomial of degree $j$ with parity $H e _ {j}(-x) = (-1)^{j}H e _ {j}(x)$. Differentiating the generating function $\exp(xt - t^{2}/2) = \sum _ {j=0}^{\infty}He _ {j}(x)\frac{t^{j}}{j!}$ with respect to $x$ and $t$ immediately gives the Appell derivative rule $H e _ {j}'(x) = j H e _ {j-1}(x)$ ($j \ge 1$) and the three-term recurrence $H e _ {j+1}(x) = x H e _ {j}(x) - j H e _ {j-1}(x)$ ($j \ge 1$, with $H e _ {0}(x) = 1, H e _ {1}(x) = x$), while the chain rule verifies the physicists' Rodrigues formula $H _ {j}(x) = 2^{j/2}He _ {j}(\sqrt{2}x) = (-1)^{j}e^{x^{2}}\frac{d^{j}}{dx^{j}}(e^{-x^{2}})$.

**Note.** The passage gives the derivative definition, the explicit sum, the polynomials of degrees zero through six, and the alternative scaling used in physics. Section 5.10 Hermite Polynomials. Source passage: Ch_05/Ch_05.md, lines 326-356; manuscript p. 119-120.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9)

---

### Theorem 5.25

**Depends on:** Definition (5.10 Hermite polynomials), Definition 5.1

**Regime.** Deterministic polynomial identities under standard normal weighting, for nonnegative integers m < j.

**Delivers.** Squared norms, orthogonality, vanishing lower-order integrals, and the weighted derivative identity.

**Statement.**
**Theorem 5.25 Properties of the Hermite Polynomials**. For non-negative integers $m\lt j$

1. $\int _ {-\infty}^{\infty}\left(H e _ {j}(x)\right)^{2} \phi(x) d x=j!$
2. $\int _ {-\infty}^{\infty} H e _ {m}(x) H e _ {j}(x) \phi(x) d x=0$
3. $\int _ {-\infty}^{\infty} x^{m} H e _ {j}(x) \phi(x) d x=0$
4. $\frac{d}{d x}\left(H e _ {j}(x) \phi(x)\right)=-H e _ {j+1}(x) \phi(x)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of parts 1–4 and $L^{2}(\phi)$ completeness): Clarifying the index quantifiers, parts 1 and 4 hold for every integer $j \ge 0$ (including $j = 0$, where no non-negative integer $m \lt 0$ exists), part 3 holds for $0 \le m \lt j$, and part 2 holds for all non-negative integers $m \ne j$ by symmetry. For part 4, `Definition (5.10 Hermite polynomials)` gives $He _ {j}(x)\phi(x) = (-1)^{j}\phi^{(j)}(x)$, so differentiating once yields $\frac{d}{dx}(He _ {j}(x)\phi(x)) = (-1)^{j}\phi^{(j+1)}(x) = -(-1)^{j+1}\phi^{(j+1)}(x) = -He _ {j+1}(x)\phi(x)$. Next, for any polynomial $P(x)$ (or $C^{j}$ function whose derivatives of orders $0, \dots, j$ all have polynomial growth) and any $k \ge 0$, $\int _ {-\infty}^{\infty}\vert P(x)\vert\phi(x)\thinspace dx \lt \infty$ (`Theorem 5.1`, `Theorem 5.4`) and $\lim _ {\vert x\vert \to \infty}P(x)\phi^{(k)}(x) = \lim _ {\vert x\vert \to \infty}(-1)^{k}P(x)He _ {k}(x)\phi(x) = 0$ because $\exp(-x^{2}/2)$ dominates all powers of $\vert x\vert$. Substituting $He _ {j}(x)\phi(x) = (-1)^{j}\phi^{(j)}(x)$ and integrating by parts $j$ times on $[-A, A]$ via `Theorem A.21` while letting $A \to \infty$ (with all boundary terms vanishing) yields the $j$-th order Stein / Gaussian integration-by-parts master identity $\int _ {-\infty}^{\infty}P(x)He _ {j}(x)\phi(x)\thinspace dx = (-1)^{j}\int _ {-\infty}^{\infty}P(x)\phi^{(j)}(x)\thinspace dx = \int _ {-\infty}^{\infty}P^{(j)}(x)\phi(x)\thinspace dx$ (generalizing the $j = 1$ case $𝔼[Z P(Z)] = 𝔼[P'(Z)]$ of Chen, Goldstein, and Shao (2011, Lemma 2.1); taking $P(x) = e^{i t x}$ also gives the Fourier–Hermite identity $\int _ {-\infty}^{\infty}e^{itx}He _ {j}(x)\phi(x)\thinspace dx = (it)^{j}e^{-t^{2}/2}$ of `Result (9.8 Gaussian Hermite transform)` and Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1)). Setting $P(x) = x^{m}$ with $0 \le m \lt j$ gives $P^{(j)} \equiv 0$, proving part 3; setting $P(x) = H e _ {m}(x)$ with $0 \le m \lt j$ gives $\deg(He _ {m}) = m \lt j$ so $He _ {m}^{(j)} \equiv 0$, proving part 2; and setting $P(x) = H e _ {j}(x) = x^{j} + R _ {j-2}(x)$ ($\deg(R _ {j-2}) \le j - 2$) gives $He _ {j}^{(j)}(x) \equiv j!$, so $\int _ {-\infty}^{\infty}(He _ {j}(x))^{2}\phi(x)\thinspace dx = j!\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = j!$ by `Theorem 5.1`, proving part 1. Furthermore, $\lbrace He _ {j}/\sqrt{j!} : j \ge 0\rbrace$ is a **complete orthonormal basis** of the Hilbert space $L^{2}(ℝ, \phi(x)\thinspace dx)$ (Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1); Bass (2024, Proposition 19.14)): if $g \in L^{2}(ℝ, \phi(x)\thinspace dx)$ satisfies $\int _ {-\infty}^{\infty}g(x)He _ {j}(x)\phi(x)\thinspace dx = 0$ for all $j \ge 0$, then since $\mathop{\mathrm{span}}\nolimits\lbrace He _ {0}, \dots, He _ {n}\rbrace = \mathop{\mathrm{span}}\nolimits\lbrace1, x, \dots, x^{n}\rbrace$, $\int _ {-\infty}^{\infty}x^{n}g(x)\phi(x)\thinspace dx = 0$ for every $n \ge 0$; for any $t \in ℝ$, Cauchy–Schwarz and `Theorem 5.3` give $\sum _ {n=0}^{\infty}\frac{\vert t\vert^{n}}{n!}\int _ {-\infty}^{\infty}\vert x\vert^{n}\vert g(x)\vert\phi(x)\thinspace dx = \int _ {-\infty}^{\infty}e^{\vert t\vert\vert x\vert}\vert g(x)\vert\phi(x)\thinspace dx \le \Vert g\Vert _ {L^{2}(\phi)}(𝔼[e^{2\vert t\vert\vert Z\vert}])^{1/2} \lt \infty$, so `Theorem A.26` justifies $\int _ {-\infty}^{\infty}e^{itx}g(x)\phi(x)\thinspace dx = \sum _ {n=0}^{\infty}\frac{(it)^{n}}{n!}\int _ {-\infty}^{\infty}x^{n}g(x)\phi(x)\thinspace dx = 0$ for all $t \in ℝ$, and Fourier uniqueness for $g\phi \in L^{1}(ℝ)$ (Bass (2024, Theorem 16.7)) yields $g(x)\phi(x) = 0$ a.e., hence $g = 0$ a.e.

**Note.** Section 5.10 Hermite Polynomials. Source passage: Ch_05/Ch_05.md, lines 360-365; manuscript p. 120.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (3) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/HermitePolynomials.lean#L324-L345). Also: [`theorem_5_25_part1`](../../../lean/Hansen_PSE/Ch05/HermitePolynomials.lean#L266-L290), [`theorem_5_25_part4`](../../../lean/Hansen_PSE/Ch05/HermitePolynomials.lean#L195-L200)

---

[Previous part](part_02.md) · End of [`ch05`](../ch05.md)
