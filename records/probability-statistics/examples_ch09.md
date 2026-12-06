<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch09.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 2 entries (2 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (9.4 truncated standardized mean)

**Depends on:** none

**Statement.**
Consider the example from Section 7.12. Recall that $\bar{X} _ {n} \leq 1$. This means that the standardized sample mean satisfies

$$
    \frac{\bar{X} _ {n}}{\sqrt{\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]}} \leq \sqrt{\frac{n p}{1-p}} .
$$

Suppose $p=1 /(n+1)$. The statistic is truncated at 1. It follows that the N(0, 1) approximation is not accurate, in particular in the right tail.

**Note (addendum).** Mathematical completion: For i.i.d. $X _ {1}, \dots, X _ {n}$ drawn from the two-point law of Section 7.12 / Theorem 7.9 ($ℙ[X _ {i} = 1] = 1 - p$ and $ℙ[X _ {i} = -(1 - p)/p] = p$, $p \in (0, 1){}$), one has $𝔼[X _ {i}] = (1 - p) - (1 - p) = 0$ and $\mathop{\mathrm{var}}\nolimits[X _ {i}] = 𝔼[X _ {i}^{2}] = (1 - p) + \frac{(1 - p)^{2}}{p} = \frac{1 - p}{p}$, so $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \frac{1 - p}{np}$. Since $X _ {i} \le 1$ almost surely, $\bar{X} _ {n} \le 1$ and the standardized mean $Z _ {n} := \sqrt{n}(\bar{X} _ {n} - 𝔼[X _ {i}])/\sqrt{\mathop{\mathrm{var}}\nolimits[X _ {i}]} = \bar{X} _ {n}/\sqrt{\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]}$ satisfies $Z _ {n} \le \sqrt{np/(1 - p)}$ almost surely. Along $p _ {n} = 1/(n + 1)$, $\sqrt{np _ {n}/(1 - p _ {n})} = 1$, so $ℙ _ {F _ {n}}[Z _ {n} \le x] = 1$ for every $x \ge 1$ and $\sup _ {F} \vert ℙ _ {F}[Z _ {n} \le 1] - \Phi(1)\vert \ge 1 - \Phi(1) \approx 0.1587 \gt 0$ fails to vanish (indeed $1 - Z _ {n} = \frac{n + 1}{n}\sum _ {i=1}^{n} \mathbb{1}\lbrace X _ {i} = -n\rbrace \xrightarrow{d} \mathrm{Poisson}(1){}$). Theorem 9.5 is not contradicted along $\lbrace F _ {n}\rbrace$ because although $\mathop{\mathrm{var}}\nolimits _ {F _ {n}}[X] = n \ge 1$, for every $r \gt 2$ we have $𝔼 _ {F _ {n}}\vert X\vert^{r} = \frac{n}{n + 1} + \frac{n^{r}}{n + 1} \sim n^{r-1} \to \infty$, and the standardized Lyapunov ratio $n^{-(r-2)/2}𝔼 _ {F _ {n}}\vert X/\sqrt{\mathop{\mathrm{var}}\nolimits _ {F _ {n}}[X]}\vert^{r} \sim 1 \not\to 0$ (consistent with the Berry-Esseen bound of Chen, Goldstein, and Shao (2011, Theorem 3.4)).

**Note.** Section 7.12, in the proof of Theorem 7.9, specifies the two-point law used here. It places probability 1 − p at 1 and probability p at (p − 1)/p. Section 9.4 Uniform CLT. Source passage: Ch_09/Ch_09.md, lines 135-141; manuscript p. 181.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7

---

### Example (9.7 bounded means without moment convergence)

**Depends on:** Theorem 9.8

**Statement.**
We next consider conditions under which $𝔼\left[Z _ {n}\right]$ converges to $𝔼[Z]$. One might guess that the conditions of Theorem 9.8 would be sufficient, but a counter-example demonstrates that this is incorrect. Let $Z _ {n}$ be a random variable which equals $n$ with probability ${1} / n$ and equals 0 with probability ${1}-1 / n$. Then $Z _ {n} \xrightarrow[d]{ } Z$ where $ℙ[Z=0]=1$. We can also calculate that $𝔼\left[Z _ {n}\right]=1$. Thus the assumptions of Theorem 9.8 are satisfied. However, $𝔼\left[Z _ {n}\right]=1$ does not converge to $𝔼[Z]=0$. Thus the boundedness of moments $𝔼\left\vert Z _ {n}\right\vert \leq C\lt\infty$ is not sufficient to ensure the convergence of moments. The problem is due to a lack of what is called "tightness" of the sequence of distributions. The culprit is the small probability mass ${ }^{1}$ which "escapes to infinity".

${ }^{1}$ The probability mass at $n$.

**Note (addendum).** The text attributes the example to a lack of tightness of the distributions. Its variables converge in probability to zero and their laws are tight, while the nonvanishing first-moment contribution from the escaping mass prevents uniform integrability.

**Note (addendum).** Mathematical completion: Realizing the sequence on a common probability space via $U \sim \mathrm{Uniform}(0, 1)$ and $Z _ {n} = n\mathbb{1}\lbrace U \le 1/n\rbrace$ (cf. Davidson (1994, Example 12.7)) shows that $Z _ {n}(\omega) = 0$ for all $n \gt 1/U(\omega)$, so in fact $Z _ {n} \to 0$ almost surely and $Z _ {n} \xrightarrow{p} 0$ (not merely $Z _ {n} \xrightarrow{d} 0$). Clarifying the informal prose 'lack of \"tightness\" of the sequence of distributions' on line 231: in standard probability terminology (`Definition (8.14 boundedness in probability)` and Billingsley (1999, Theorem 1.3)), the laws of $\lbrace Z _ {n}\rbrace$ *are* tight because $\sup _ {n \ge 1} ℙ[\vert Z _ {n}\vert \gt M] \le \min(1, 1/\lceil M\rceil) \to 0$ as $M \to \infty$ (the probability mass ${1}/n$ vanishes); what escapes to infinity is the $L^{1}$*-weighted moment mass* $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = n \cdot ℙ[U \le 1/n] = 1$ for every $n \gt M$, giving $\lim _ {M \to \infty} \limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 1 \ne 0$ in violation of Definition 9.1.

**Note.** The closing line is footnote 1 from folio 184. Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 231-231, 647-647; manuscript p. 183-184.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
