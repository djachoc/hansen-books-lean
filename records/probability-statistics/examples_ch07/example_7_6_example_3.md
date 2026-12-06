[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.6 Example 3)

**Depends on:** none

**Statement.**
**Example 3:** Assume the observations are i.i.d. Cauchy with density $f(x)=1 /\left(\pi\left(1+x^{2}\right)\right)$. The assumption $𝔼\vert X\vert\lt\infty$ fails. The characteristic function of the Cauchy distribution ${ }^{1}$ is $C(t)=\exp (-\vert t\vert)$. This result means that the characteristic function of $\bar{X} _ {n}$ is

$$
    𝔼\left[\exp \left(i t \bar{X} _ {n}\right)\right]=\prod _ {i=1}^{n} 𝔼\left[\exp \left(\frac{i t X _ {i}}{n}\right)\right]=C\left(\frac{t}{n}\right)^{n}=\exp \left(-\left\vert\frac{t}{n}\right\vert\right)^{n}=\exp (-\vert t\vert)=C(t) .
$$

This is the characteristic function of $X$. Hence $\bar{X} _ {n} \sim$ Cauchy has the same distribution as $X$. Thus $\bar{X} _ {n}$ does not converge in probability.

This example shows the importance of the finite mean assumption. If $𝔼\vert X\vert\lt\infty$ fails the sample mean will not converge in probability to a finite value.

${ }^{1}$ Finding the characteristic function of the Cauchy distribution is an exercise in advanced calculus so is not presented here.

**Note (addendum).** The closing sentence says that if E&#124;X&#124; < ∞ fails the sample mean will not converge in probability to a finite value. The Cauchy calculation shows this for the Cauchy case; a finite absolute mean is sufficient for the WLLN (Theorem 7.4), and its failure alone does not imply non-convergence.

**Note (addendum).** Mathematical completion: Four analytical steps substantiate the Cauchy example (Davidson (1994, Example 18.18)) and clarify the $𝔼\vert X\vert = \infty$ boundary: (1) $𝔼\vert X\vert = \frac{2}{\pi}\lim _ {M \to \infty} \int _ {0}^{M} \frac{x}{1 + x^{2}}\thinspace dx = \frac{1}{\pi}\lim _ {M \to \infty} \ln(1 + M^{2}) = \infty$; (2) to derive $C(t) = e^{-\vert t\vert}$ without contour integration, note $\int _ {-\infty}^{\infty} e^{ixu}\frac{1}{2}e^{-\vert u\vert}\thinspace du = \frac{1}{2}(\frac{1}{1 - ix} + \frac{1}{1 + ix}) = \frac{1}{1 + x^{2}}$, so for any ${\epsilon \gt 0}$, Fubini's Theorem (`Theorem A.23`) gives $\frac{1}{\pi}\int _ {-\infty}^{\infty} \frac{e^{itx - \epsilon\vert x\vert}}{1 + x^{2}}\thinspace dx = \int _ {-\infty}^{\infty} e^{-\vert u\vert}\frac{\epsilon}{\pi(\epsilon^{2} + (t + u)^{2})}\thinspace du \to e^{-\vert t\vert}$ as ${\epsilon \downarrow 0}$ by `Theorem A.26`; (3) uniqueness of characteristic functions (van der Vaart (1998, Lemma 2.15)) implies $\bar{X} _ {n} \sim \mathop{\mathrm{Cauchy}}\nolimits$, whence for every $c \in ℝ$, $ℙ[\vert\bar{X} _ {n} - c\vert \le 1] = \frac{1}{\pi}(\arctan(c + 1) - \arctan(c - 1)) \le \frac{1}{2} \lt 1$, ruling out $\bar{X} _ {n} \xrightarrow{p} c$; and (4) $𝔼\vert X _ {1}\vert = \infty$ does not by itself rule out $\bar{X} _ {n} \xrightarrow{p} \mu \in ℝ$ (by van der Vaart (1998, Proposition 2.16), i.i.d. $\bar{X} _ {n} \xrightarrow{p} \mu$ holds iff the characteristic function is differentiable at ${0}$ with $\varphi _ {X}^{\prime}(0) = i\mu$, whereas $𝔼\vert X _ {1}\vert = \infty$ always rules out $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} \mu$ by Kolmogorov's converse in `Theorem 7.12`): let $(X _ {i}) _ {i \ge 1}$ be i.i.d. symmetric with $ℙ[X _ {1} \gt x] = ℙ[X _ {1} \lt -x] = (2x\ln x)^{-1}$ for $x \ge e$, $ℙ[0 \lt \vert X _ {1}\vert \le e] = 0$, and $ℙ[X _ {1} = 0] = 1 - e^{-1}$. Then $𝔼\vert X _ {1}\vert \ge \int _ {e}^{\infty} (x\ln x)^{-1}\thinspace dx = \infty$, yet on $(e, \infty)$ $\vert X _ {1}\vert$ has density $\frac{\ln x + 1}{x^{2}(\ln x)^{2}} \le \frac{2}{x^{2}\ln x}$, so for $n \ge 8 \gt e^{2}$ truncating $\widetilde{X} _ {n,i} = X _ {i}\mathbb{1}\lbrace\vert X _ {i}\vert \le n\rbrace$ gives $ℙ[\bar{X} _ {n} \ne \bar{\widetilde{X}} _ {n}] \le nℙ[\vert X _ {1}\vert \gt n] = (\ln n)^{-1} \to 0$ and $\mathop{\mathrm{var}}\nolimits[\bar{\widetilde{X}} _ {n}] \le n^{-1}(\int _ {e}^{\sqrt{n}} \frac{2}{\ln x}\thinspace dx + \int _ {\sqrt{n}}^{n} \frac{2}{\ln x}\thinspace dx) \le 2n^{-1/2} + 4(\ln n)^{-1} \to 0$, yielding $\bar{X} _ {n} \xrightarrow{p} 0$.

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 181-189, 730-730; manuscript p. 154.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
