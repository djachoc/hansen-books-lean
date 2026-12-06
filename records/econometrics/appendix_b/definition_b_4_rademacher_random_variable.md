[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Definition (B.4 Rademacher random variable)

**Depends on:** none

**Statement.**
Some of the following inequalities make use of **Rademacher** random variables $\varepsilon$ which are two-point discrete variables satisfying

$$
    \begin{aligned}
    ℙ[\varepsilon=1] & =\frac{1}{2} \cr
    ℙ[\varepsilon=-1] & =\frac{1}{2} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formally, a Rademacher random variable is a Borel-measurable map $\varepsilon : (\Omega, ℱ, ℙ) \to ℝ$ with pushforward law $ℙ \circ \varepsilon^{-1} = \frac{1}{2}\delta _ {-1} + \frac{1}{2}\delta _ {+1}$. Consequently, $\vert\varepsilon\vert = 1$ and $\varepsilon^{2} = 1$ on $\lbrace\varepsilon \in \lbrace-1, 1\rbrace\rbrace$ ($ℙ$-a.s.), $\varepsilon$ is symmetric ($-\varepsilon \stackrel{d}{=} \varepsilon$), all odd moments vanish ($𝔼[\varepsilon^{2k+1}] = 0$), all even moments equal ${1}$ ($𝔼[\varepsilon^{2k}] = 1$), and its cumulant generating function satisfies $\log 𝔼[e^{a\varepsilon}] = \log \cosh(a) \le a^{2}/2$ for all $a \in ℝ$, making $\varepsilon$ sub-Gaussian with optimal variance proxy ${1}$ (Boucheron, Lugosi, and Massart (2013, Lemma 2.2)).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 277-284; manuscript p. 983.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001)
