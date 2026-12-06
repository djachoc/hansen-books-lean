[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.6

**Depends on:** Definition (17.3 kernel density estimator), Theorem 17.1, Theorem 17.2

**Regime.** i.i.d. observations, local continuity of f, h tending to zero and nh tending to infinity. inherited: Condition (17.1 density estimation setting).

**Delivers.** Pointwise convergence in probability of the kernel density estimator to f(x).

**Statement.**
**Theorem 17.6** If $f(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$ and $n h \rightarrow \infty, \widehat{f}(x) \xrightarrow[p]{ } f(x)$.

**Referenced equations:**

$$
    𝔼[\widehat{f}(x)]=f(x)+o(1) . \qquad (17.4)
$$

$$
    V _ {\widehat{f}}=\frac{f(x) R _ {K}}{n h}+o\left(\frac{1}{n h}\right) \qquad (17.7)
$$

**Proof.**
Theorem 17.6 follows from (17.4) and (17.7).

**Note (addendum).** Mathematical completion: Assumes i.i.d. observations $X _ 1, \dots, X _ n$ with density $f$ continuous at $x$ (or in an open neighborhood $𝒩$ of $x$), a kernel $K$ satisfying `Definition 17.1` (unit variance `Definition 17.2` is not needed), and either `Condition (17.16 bounded kernel support)`, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u) = 0$ (Parzen (1962, Theorem 2A); compare `hansen_2022_econometrics :: Theorem 19.8`). Along any deterministic sequence $h = h _ n \gt 0$ with $h _ n \to 0$ and $n h _ n \to \infty$ as $n \to \infty$, (17.4) in `Theorem 17.1` gives $\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)] = 𝔼[\widehat{f}(x)] - f(x) \to 0$, and (17.7) in `Theorem 17.2` gives $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] = \frac{f(x)R _ K}{n h _ n} + o((n h _ n)^{-1}) \to 0$; hence $𝔼[(\widehat{f}(x) - f(x))^2] = (\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)])^2 + \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] \to 0$, and Markov/Chebyshev's inequality (`Theorem 7.2` and `Theorem 7.3`) yields $ℙ(\vert\widehat{f}(x) - f(x)\vert \gt \epsilon) \le \epsilon^{-2}𝔼[(\widehat{f}(x) - f(x))^2] \to 0$ for every ${\epsilon \gt 0}$, proving $\widehat{f}(x) \xrightarrow{p} f(x)$. (For downstream applications such as bounding $\widehat{f}(x)$ away from zero in the denominator of `hansen_2022_econometrics :: Definition (19.3 Nadaraya-Watson estimator)`, pointwise consistency strengthens to *uniform* sup-norm consistency and exact rates via empirical-process VC bounds (`Theorem 18.7`): by Giné and Guillou (2002, Theorem 2.3) and Giné and Guillou (2002, Theorem 3.3)—and uniformly over shrinking bandwidth ranges $a _ n \le h \le b _ n$ by Einmahl and Mason (2005, Theorem 1) and Einmahl and Mason (2005, Corollary 1); cf. Li and Racine (2007, Theorem 1.4) on compact sets—if $f$ is bounded and uniformly continuous on $ℝ$, $K$ is compactly supported and of bounded variation on $ℝ$ (condition $(K _ 2){}$), $h _ n \downarrow 0$, $n h _ n \uparrow \infty$, $n h _ n / \log(1/h _ n) \to \infty$, $\log(1/h _ n) / \log\log n \to \infty$, and $h _ n \le c\thinspace h _ {2n}$ for some $c \gt 0$ (condition $(W _ 2){}$), then $\lim _ {n\to\infty}\sqrt{\frac{n h _ n}{2\log(1/h _ n)}}\Vert\widehat{f} - 𝔼[\widehat{f}]\Vert _ \infty = R _ K^{1/2}\Vert f\Vert _ \infty^{1/2}$ a.s., giving $\sup _ {x \in ℝ}\vert\widehat{f}(x) - f(x)\vert = O _ {\mathrm{a.s.}}\negthinspace\bigl(\sqrt{\frac{\log n}{n h _ n}} + h _ n^2\bigr)$ whenever $\Vert f''\Vert _ \infty \lt \infty$.)

**Note.** The sentence after the consistency interpretation identifies the two moment limits from which the result follows. Here script N denotes a neighborhood of x, as introduced in Section 17.4. Section 17.14 Asymptotic Distribution. Source passage: Ch_17/Ch_17.md, lines 555-555; proof lines 558-558; manuscript p. 351.

**Note (references).** (1) Einmahl, U. and Mason, D.M. (2005). "Uniform in bandwidth consistency of kernel-type function estimators." The Annals of Statistics, 33(3), 1380-1403. · [DOI 10.1214/009053605000000129](https://doi.org/10.1214/009053605000000129) (2) Giné, E. and Guillou, A. (2002). "Rates of strong uniform consistency for multivariate kernel density estimators." Annales de l'Institut Henri Poincaré (B) Probabilités et Statistiques, 38(6), 907-921. · [DOI 10.1016/S0246-0203(02)01128-7](https://doi.org/10.1016/S0246-0203(02)01128-7) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (5) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L827-L910). Also: [`theorem_17_6_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1271-L1288), [`theorem_17_6`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L26-L107)
