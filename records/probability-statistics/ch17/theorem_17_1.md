[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.1

**Depends on:** Definition (17.3 kernel density estimator), Result (17.4 expected kernel density estimate), Definition 17.2, Condition (17.16 bounded kernel support)

**Regime.** i.i.d. observations, h tending to zero, local continuity of f for (17.4) or of its second derivative for (17.5). The second expansion uses a unit-variance kernel. Section 17.16 assumes bounded kernel support for the proof. inherited: Definition 17.2, Condition (17.16 bounded kernel support).

**Delivers.** Pointwise asymptotic unbiasedness and a second-order expansion of the smoothing bias.

**Statement.**
**Theorem 17.1** If $f(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$

$$
    𝔼[\widehat{f}(x)]=f(x)+o(1) . \qquad (17.4)
$$

If $f^{\prime \prime}(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) . \qquad (17.5)
$$

**Referenced equations:**

$$
    \begin{aligned}
    & =\int _ {-\infty}^{\infty} K(u) f(x+h u) d u \cr
    & =f(x)+\int _ {-\infty}^{\infty} K(u)(f(x+h u)-f(x)) d u \qquad (17.3)
    \end{aligned}
$$

**Proof.**
We first show (17.4). Fix ${\epsilon\gt0}$. Since $f(x)$ is continuous in some neighborhood $𝒩$ there exists a ${\delta\gt0}$ such that $\vert v\vert \leq \delta$ implies $\vert f(x+v)-f(x)\vert \leq \epsilon$. Set $h \leq \delta / a$. Then $\vert u\vert \leq a$ implies $\vert h u\vert \leq \delta$ and $\vert f(x+h u)-f(x)\vert \leq \epsilon$. Then using (17.3)

$$
    \begin{aligned}
    \vert 𝔼[\widehat{f}(x)-f(x)]\vert & =\left\vert\int _ {-a}^{a} K(u)(f(x+h u)-f(x)) d u\right\vert \cr
    & \leq \int _ {-a}^{a} K(u)\vert f(x+h u)-f(x)\vert d u \cr
    & \leq \epsilon \int _ {-a}^{a} K(u) d u \cr
    & =\epsilon .
    \end{aligned}
$$

Since $\epsilon$ is arbitrary this shows that $\vert 𝔼[\widehat{f}(x)-f(x)]\vert=o(1)$ as $h \rightarrow 0$, as claimed.

We next show (17.5). By the mean-value theorem

$$
    \begin{aligned}
    f(x+h u) & =f(x)+f^{\prime}(x) h u+\frac{1}{2} f^{\prime \prime}\left(x+h u^{\ast}\right) h^{2} u^{2} \cr
    & =f(x)+f^{\prime}(x) h u+\frac{1}{2} f^{\prime \prime}(x) h^{2} u^{2}+\frac{1}{2}\left(f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right) h^{2} u^{2}
    \end{aligned}
$$

where $u^{\ast}$ lies between 0 and $u$. Substituting into (17.3) and using $\int _ {-\infty}^{\infty} K(u) u d u=0$ and $\int _ {-\infty}^{\infty} K(u) u^{2} d u=1$ we find

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+h^{2} R(h)
$$

where

$$
    R(h)=\frac{1}{2} \int _ {-\infty}^{\infty}\left(f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right) u^{2} K(u) d u.
$$

It remains to show that $R(h)=o(1)$ as $h \rightarrow 0$. Fix ${\epsilon\gt0}$. Since $f^{\prime \prime}(x)$ is continuous is some neighborhood $𝒩$ there exists a ${\delta\gt0}$ such that $\vert v\vert \leq \delta$ implies $\left\vert f^{\prime \prime}(x+v)-f^{\prime \prime}(x)\right\vert \leq \epsilon$. Set $h \leq \delta / a$. Then $\vert u\vert \leq a$ implies $\left\vert h u^{\ast}\right\vert \leq\vert h u\vert \leq \delta$ and $\left\vert f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right\vert \leq \epsilon$. Then

$$
    \vert R(h)\vert \leq \frac{1}{2} \int _ {-\infty}^{\infty}\left\vert f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right\vert u^{2} K(u) d u \leq \frac{\epsilon}{2}.
$$

Since $\epsilon$ is arbitrary this shows that $R(h)=o(1)$. This completes the proof.

**Note (addendum).** Mathematical completion: Assumes $X _ 1, \dots, X _ n$ share marginal density $f$, $𝒩$ is an open neighborhood of $x$, $h \gt 0$, and $K$ satisfies `Definition 17.1` for (17.4) (where continuity of $f$ at the single point $x$ already suffices and symmetry/unit variance are not needed; cf. Bochner's lemma in Parzen (1962, Theorem 1A)) and additionally `Definition 17.2` ($\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$) for (17.5) (Li and Racine (2007, Theorem 1.1); compare regression bias in `hansen_2022_econometrics :: Theorem 19.1`). In the printed bounded-support proof of (17.5) via `Theorem A.16`, $u \mapsto f''(x + h u^\ast(u))$ is Borel measurable on $ℝ \setminus \lbrace0\rbrace$ without invoking Choice because $f''(x + h u^\ast(u)) = 2(hu)^{-2}(f(x + hu) - f(x) - f'(x)hu)$ (or by using the integral remainder $h^2 u^2\int _ 0^1(1 - t)f''(x + thu)\thinspace dt$ from `Theorem A.21`). To drop `Condition (17.16 bounded kernel support)` (covering the Gaussian kernel $K = \phi$), assume either $\Vert f\Vert _ \infty \lt \infty$ or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ for (17.5) (respectively $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u) = 0$ for (17.4), as in Parzen (1962, Theorem 1A)): given ${\epsilon \gt 0}$, pick ${\delta \gt 0}$ so $(x - \delta, x + \delta) \subset 𝒩$ with $\vert f(x + v) - f(x)\vert \le \epsilon$ (respectively $\vert f''(x + v) - f''(x)\vert \le \epsilon$) for $\vert v\vert \le \delta$, and split $ℝ$ into $\lbrace\vert u\vert \le \delta/h\rbrace$ and $\lbrace\vert u\vert \gt \delta/h\rbrace$. On $\lbrace\vert u\vert \le \delta/h\rbrace$, $\vert hu\vert \le \delta$, so the inner integral is at most $\epsilon\int _ {-\infty}^\infty K(u)\thinspace du = \epsilon$ in (17.4) and $\frac{\epsilon}{2}\int _ {-\infty}^\infty u^2 K(u)\thinspace du = \frac{\epsilon}{2}$ in (17.5). On $\lbrace\vert u\vert \gt \delta/h\rbrace$, in (17.5) the polynomial tail satisfies $h^{-2}\int _ {\vert u\vert \gt \delta/h}(\vert f(x)\vert + \vert f'(x)\vert h\vert u\vert + \frac{1}{2}\vert f''(x)\vert h^2 u^2)K(u)\thinspace du$ ${} \le (\delta^{-2}\vert f(x)\vert + \delta^{-1}\vert f'(x)\vert + \frac{1}{2}\vert f''(x)\vert)\int _ {\vert u\vert \gt \delta/h} u^2 K(u)\thinspace du$ ${} \to 0$ as $h \to 0^+$ by `Theorem A.26` since $u^2 K(u) \in L^1(ℝ)$, while $h^{-2}\int _ {\vert u\vert \gt \delta/h} K(u)f(x + hu)\thinspace du \to 0$ both when $\Vert f\Vert _ \infty \lt \infty$ (bounded by $\Vert f\Vert _ \infty \delta^{-2}\int _ {\vert u\vert \gt \delta/h} u^2 K(u)\thinspace du \to 0$) and when $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ for arbitrary $f \in L^1(ℝ)$ (via $v = x + h u$, $\int _ {\vert v - x\vert \gt \delta} h^{-3}K((v - x)/h)f(v)\thinspace dv \le \delta^{-3}(\sup _ {\vert u\vert \gt \delta/h}\vert u\vert^3 K(u))\int _ {-\infty}^\infty f(v)\thinspace dv \to 0$); the same split with $\delta^{-1}\sup _ {\vert u\vert \gt \delta/h}\vert u\vert K(u) \to 0$ (or $2\Vert f\Vert _ \infty\int _ {\vert u\vert \gt \delta/h} K(u)\thinspace du \to 0$) proves (17.4). (Non-asymptotically, if $f$ belongs to the Hölder class $\Sigma(\beta, L)$ of Tsybakov (2009, Definition 1.2) with $\beta = 2$, i.e., $\vert f'(x + v) - f'(x)\vert \le L\vert v\vert$ for all $x, v \in ℝ$, Tsybakov (2009, Proposition 1.2) yields the uniform finite-sample bound $\vert 𝔼[\widehat{f}(x)] - f(x)\vert \le L h^2\int _ {-\infty}^\infty u^2 K(u)\thinspace du = L h^2$ for all $h \gt 0$.)

**Note.** Section 17.4 defines the script N as a neighborhood of x immediately preceding the theorem. Section 17.4 Bias of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 169-179; proof lines 598-638; manuscript p. 342.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L1184-L1201). Also: [`theorem_17_1_of_hasLaw`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L905-L946), [`theorem_17_1_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L806-L825), [`isNormalizedSecondOrderKernel_gaussianPDFReal`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L760-L804), [`theorem_17_1_part1`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L453-L470), [`theorem_17_1_part2`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L472-L579), [`theorem_17_1`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L581-L596)
