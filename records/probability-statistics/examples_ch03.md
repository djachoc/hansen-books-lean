<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch03.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (3.14 Student t tail comparison)

**Depends on:** Definition (3.14 Student t distribution), Definition (3.13 Cauchy distribution), Definition (3.12 standard normal and scaled density notation)

**Statement.**
Plots of the student $t$ density function are displayed in Figure 3.3(a) for $r=1$ (Cauchy), 2, 5, and $\infty$ (Normal). The density function of the student $t$ is bell-shaped like the normal, but the $t$ has thicker tails.

**Note (addendum).** Mathematical completion: Analytically, for every $r \gt 0$, $f(x \mid r)$ in (3.1) is smooth, symmetric about ${0}$, and strictly unimodal with unique mode at $x = 0$ since $f'(x \mid r) = -\frac{r+1}{r}x(1 + x^{2}/r)^{-1}f(x \mid r)$ has the strict sign of $-x$ on $ℝ \setminus \lbrace0\rbrace$. As $\vert x\vert \to \infty$, $f(x \mid r) \sim c _ {r}\vert x\vert^{-(r+1)}$ with $c _ {r} := \frac{\Gamma((r+1)/2)r^{r/2}}{\sqrt{\pi}\Gamma(r/2)}$ decays algebraically, so $1 - F _ {r}(x) \sim \frac{c _ {r}}{r}x^{-r}$ is regularly varying of index $-r$ and lies in the Fréchet maximum domain of attraction $D(\Phi _ {r})$ (Resnick (1987, Proposition 1.11)), whereas $\phi(x) = (2\pi)^{-1/2}e^{-x^{2}/2}$ decays super-exponentially, giving $\lim _ {\vert x\vert \to \infty} \frac{\phi(x)}{f(x \mid r)} = 0$ (and $\lim _ {\vert x\vert \to \infty} \frac{f(x \mid r _ {2})}{f(x \mid r _ {1})} = 0$ whenever $0 \lt r _ {1} \lt r _ {2} \lt \infty$).

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 343-343; manuscript p. 62.

**Note (references).** (1) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)

---

### Example (3.15 unit variance logistic comparison)

**Depends on:** Definition (3.15 logistic distribution), Definition (3.12 standard normal and scaled density notation)

**Statement.**
A Logistic density function scaled to have unit variance is displayed in Figure 3.3(b). The standard normal density is plotted for contrast.

**Note (addendum).** Mathematical completion: If $L$ has the standard logistic law of `Definition (3.15 logistic distribution)`, `Result (3.15 logistic moments)` gives $𝔼[L] = 0$ and $\mathop{\mathrm{var}}\nolimits[L] = \pi^{2}/3$, so the unit-variance rescaled variable is $Z = \frac{\sqrt{3}}{\pi}L$, with CDF $F _ {Z}(z) = (1 + \exp(-\frac{\pi}{\sqrt{3}}z))^{-1}$ and density (Theorem 2.4) $f _ {Z}(z) = \frac{\pi}{\sqrt{3}}\frac{\exp(-\pi z/\sqrt{3})}{(1 + \exp(-\pi z/\sqrt{3}))^{2}} = \frac{\pi}{4\sqrt{3}}\mathop{\mathrm{sech}}\nolimits^{2}(\frac{\pi z}{2\sqrt{3}})$. Relative to $\phi(z)$, $f _ {Z}$ is more peaked at the origin ($f _ {Z}(0) = \frac{\pi}{4\sqrt{3}} \approx 0.4535 \gt \phi(0) = (2\pi)^{-1/2} \approx 0.3989$, excess kurtosis ${1.2 \gt 0}$) and has heavier exponential tails $f _ {Z}(z) \sim \frac{\pi}{\sqrt{3}}\exp(-\frac{\pi}{\sqrt{3}}\vert z\vert)$ as $\vert z\vert \to \infty$; this $\pi/\sqrt{3} \approx 1.8138$ standard-deviation factor explains why binary logit slope estimates scale approximately as $\frac{\pi}{\sqrt{3}}$ times probit slope estimates (companion `hansen_2022_econometrics :: Result (25.4 scale non-identification and identified parameters)` and `hansen_2022_econometrics :: Result (25.7 score square identity and logit variance formula)`).

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 367-367; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (3.25 six normal mixture shapes)

**Depends on:** Definition (3.25 mixture of normals)

**Statement.**
To illustrate the flexibility which can be obtained by mixtures of normals, Figure 3.7 plots six examples of mixture normal density $\text{functions}{ }^{1}$. All are normalized to have mean zero and variance one. The labels are descriptive, not formal names.

*[Figure 3.7: image not reproduced; see manuscript p. 69.]*

(a) Skewed

(b) Strongly Skewed

(c) Kurtotic

(d) Bimodal

(e) Skewed Bimodal

(f) Claw

Figure 3.7: Mixture of Normals Densities

${ }^{1}$ These are constructed based on examples presented in Marron and Wand (1992), Figure 1 and Table 1.

**Note (addendum).** Mathematical completion: For any nondegenerate mixture $Y$ with weights $p _ {m} \ge 0$ ($\sum _ {m=1}^{M} p _ {m} = 1$, at least one $p _ {m} \gt 0$), means $\tilde{\mu} _ {m} \in ℝ$, and variances $\tilde{\sigma} _ {m}^{2} \gt 0$ (such as the benchmark densities in Marron and Wand (1992, Table 1)), the mixture mean is $\bar{\mu} = \sum _ {m=1}^{M} p _ {m}\tilde{\mu} _ {m}$ and the mixture variance is $\bar{v} = \sum _ {m=1}^{M} p _ {m}(\tilde{\sigma} _ {m}^{2} + (\tilde{\mu} _ {m} - \bar{\mu})^{2}) \gt 0$; the standardized variable $X = (Y - \bar{\mu})/\sqrt{\bar{v}}$ remains in the `Definition (3.25 mixture of normals)` family with weights $p _ {m}$, means $\mu _ {m} = (\tilde{\mu} _ {m} - \bar{\mu})/\sqrt{\bar{v}}$, and variances $\sigma _ {m}^{2} = \tilde{\sigma} _ {m}^{2}/\bar{v}$, satisfying $𝔼[X] = \sum _ {m=1}^{M} p _ {m}\mu _ {m} = 0$ and $\mathop{\mathrm{var}}\nolimits[X] = \sum _ {m=1}^{M} p _ {m}(\sigma _ {m}^{2} + \mu _ {m}^{2}) = 1$ (also illustrating multimodal non-convexity in `Example (12.5 multiple local minima)`).

**Note.** Section 3.25 Mixtures of Normals. Source passage: Ch_03/Ch_03.md, lines 640-656, 848-848; manuscript p. 68-69.

**Note (references).** (1) Marron, James S. and Matt P. Wand (1992): “Exact mean integrated squared error,” *The Annals of Statistics*, 20, 712-736. · [DOI 10.1214/aos/1176348653](https://doi.org/10.1214/aos/1176348653)
