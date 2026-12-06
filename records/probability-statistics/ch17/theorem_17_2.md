[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.2

**Depends on:** Definition (17.3 kernel density estimator), Theorem 17.1, Condition (17.16 bounded kernel support)

**Regime.** i.i.d. observations for the exact variance, with local continuity of f, h tending to zero and nh tending to infinity for the expansion. The technical proof uses bounded kernel support. inherited: Condition (17.16 bounded kernel support).

**Delivers.** Exact pointwise variance and its leading term in terms of kernel roughness.

**Statement.**
**Theorem 17.2** The exact variance of $\widehat{f}(x)$ is

$$
    V _ {\widehat{f}}=\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]=\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] . \qquad (17.6)
$$

If $f(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$ and $n h \rightarrow \infty$

$$
    V _ {\widehat{f}}=\frac{f(x) R _ {K}}{n h}+o\left(\frac{1}{n h}\right) \qquad (17.7)
$$

where

$$
    R _ {K}=\int _ {-\infty}^{\infty} K(u)^{2} d u \qquad (17.8)
$$

is known as the **roughness** of the kernel $K(u)$.

**Referenced equations:**

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) . \qquad (17.5)
$$

**Proof.**
Since $\widehat{f}(x)$ is a sample average of the kernel smooths and the latter are i.i.d., the exact variance of $\widehat{f}(x)$ is

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]=\frac{1}{n^{2} h^{2}} \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right]=\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] .
$$

**Proof of Theorem 17.2** As mentioned at the beginning of the section, for simplicity assume $K(u)=0$ for $\vert u\vert\gt a$.

Equation (17.6) was shown in the text. We now show (17.7). By a derivation similar to that for Theorem 17.1, since $f(x)$ is continuous in $𝒩$

$$
    \begin{aligned}
    \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2}\right] & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)^{2} f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} f(x+h u) d u \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} f(x) d u+o(1) \cr
    & =f(x) R _ {K}+o(1).
    \end{aligned}
$$

Then since the observations are i.i.d. and using (17.5)

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2}\right]-h\left(𝔼\left[\frac{1}{h} K\left(\frac{X-x}{h}\right)\right]\right)^{2} \cr
    & =f(x) R _ {K}+o(1) .
    \end{aligned}
$$

This is identical to the stated result.

**Note (printed slip).** The proof cites (17.5), which assumes continuity of the second derivative. The limit in (17.4) supplies the bounded expectation needed under this theorem’s continuity hypothesis.

**Note (addendum).** Mathematical completion: Assumes i.i.d. (or pairwise independent identically distributed) observations $X _ 1, \dots, X _ n$ with density $f$, $n \ge 1$, $h \gt 0$, and $K$ satisfying `Definition 17.1` (unit variance `Definition 17.2` is not needed; cf. Parzen (1962, Theorem 2A), Li and Racine (2007, Theorem 1.1), and companion `hansen_2022_econometrics :: Theorem 19.2`). Boundedness $0 \le K(u) \le \bar{K}$ guarantees $𝔼[K((X - x)/h)^2] \le \bar{K}^2 \lt \infty$ without any moment condition on $X$, and $0 \lt R _ K = \int _ {-\infty}^\infty K(u)^2\thinspace du \le \bar{K}\int _ {-\infty}^\infty K(u)\thinspace du = \bar{K} \lt \infty$ ($R _ K \gt 0$ since $\int _ {-\infty}^\infty K(u)\thinspace du = 1$, and non-asymptotically $V _ {\widehat{f}}(x) \le \frac{1}{nh}\int _ {-\infty}^\infty K(u)^2 f(x + hu)\thinspace du \le \frac{\Vert f\Vert _ \infty R _ K}{nh}$ whenever $\Vert f\Vert _ \infty \lt \infty$ by Tsybakov (2009, Proposition 1.1)). Note a minor printed slip in the proof of Theorem 17.2: the sentence preceding the last display cites \"(17.5)\" (which requires continuous $f''$), whereas Theorem 17.2 assumes only continuity of $f$ in $𝒩$ (indeed at the single point $x$)—one should cite (17.4) instead, which already gives $𝔼[h^{-1}K((X - x)/h)] = f(x) + o(1)$ and hence $h(𝔼[h^{-1}K((X - x)/h)])^2 = h(f(x) + o(1))^2 = O(h) = o(1)$ as $h \to 0$. Notice also that the scaled expansion $nh V _ {\widehat{f}} = f(x)R _ K + o(1)$ holds whenever $h \to 0$ (even for fixed $n \ge 1$), while $nh \to \infty$ ensures $V _ {\widehat{f}} \to 0$. Finally, `Condition (17.16 bounded kernel support)` is unnecessary whenever $\Vert f\Vert _ \infty \lt \infty$ or $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u)^2 = 0$ (which holds for $K = \phi$), by applying the $\delta/h$ tail split of `Theorem 17.1` to the normalized density $\widetilde{K}(u) := K(u)^2 / R _ K$.

**Note.** Section 17.5 first derives the exact variance by independence. The proof in Section 17.16 refers back to this calculation and derives the expansion. Here script N denotes a neighborhood of x, as introduced in Section 17.4. Section 17.5 Variance of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 203-221; proof lines 195-199, 640-663; manuscript p. 342.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L1318-L1341). Also: [`theorem_17_2_part1_pairwise`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L794-L827), [`theorem_17_2_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1251-L1269), [`theorem_17_2_part1`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L627-L657), [`theorem_17_2_part2`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L737-L769), [`theorem_17_2`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L771-L792)
