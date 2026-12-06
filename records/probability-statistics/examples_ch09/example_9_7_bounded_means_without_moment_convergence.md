[Probability and Statistics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.7 bounded means without moment convergence)

**Depends on:** Theorem 9.8

**Statement.**
We next consider conditions under which $𝔼\left[Z _ {n}\right]$ converges to $𝔼[Z]$. One might guess that the conditions of Theorem 9.8 would be sufficient, but a counter-example demonstrates that this is incorrect. Let $Z _ {n}$ be a random variable which equals $n$ with probability ${1} / n$ and equals 0 with probability ${1}-1 / n$. Then $Z _ {n} \xrightarrow[d]{ } Z$ where $ℙ[Z=0]=1$. We can also calculate that $𝔼\left[Z _ {n}\right]=1$. Thus the assumptions of Theorem 9.8 are satisfied. However, $𝔼\left[Z _ {n}\right]=1$ does not converge to $𝔼[Z]=0$. Thus the boundedness of moments $𝔼\left\vert Z _ {n}\right\vert \leq C\lt\infty$ is not sufficient to ensure the convergence of moments. The problem is due to a lack of what is called "tightness" of the sequence of distributions. The culprit is the small probability mass ${ }^{1}$ which "escapes to infinity".

${ }^{1}$ The probability mass at $n$.

**Note (addendum).** The text attributes the example to a lack of tightness of the distributions. Its variables converge in probability to zero and their laws are tight, while the nonvanishing first-moment contribution from the escaping mass prevents uniform integrability.

**Note (addendum).** Mathematical completion: Realizing the sequence on a common probability space via $U \sim \mathrm{Uniform}(0, 1)$ and $Z _ {n} = n\mathbb{1}\lbrace U \le 1/n\rbrace$ (cf. Davidson (1994, Example 12.7)) shows that $Z _ {n}(\omega) = 0$ for all $n \gt 1/U(\omega)$, so in fact $Z _ {n} \to 0$ almost surely and $Z _ {n} \xrightarrow{p} 0$ (not merely $Z _ {n} \xrightarrow{d} 0$). Clarifying the informal prose 'lack of \"tightness\" of the sequence of distributions' on line 231: in standard probability terminology (`Definition (8.14 boundedness in probability)` and Billingsley (1999, Theorem 1.3)), the laws of $\lbrace Z _ {n}\rbrace$ *are* tight because $\sup _ {n \ge 1} ℙ[\vert Z _ {n}\vert \gt M] \le \min(1, 1/\lceil M\rceil) \to 0$ as $M \to \infty$ (the probability mass ${1}/n$ vanishes); what escapes to infinity is the $L^{1}$*-weighted moment mass* $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = n \cdot ℙ[U \le 1/n] = 1$ for every $n \gt M$, giving $\lim _ {M \to \infty} \limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 1 \ne 0$ in violation of Definition 9.1.

**Note.** The closing line is footnote 1 from folio 184. Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 231-231, 647-647; manuscript p. 183-184.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
