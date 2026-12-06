[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.11

**Depends on:** none

**Statement.**
**Definition 10.11** The **Kullback-Leibler divergence** between densities $f(x)$ and $g(x)$ is

$$
    \mathop{\mathrm{KLIC}}\nolimits(f, g)=\int f(x) \log \left(\frac{f(x)}{g(x)}\right) d x .
$$

**Note (addendum).** Mathematical completion: For general probability measures $P, Q$ on $(𝒳, ℬ)$ dominated by a common $\sigma$-finite measure $\mu$ with Radon–Nikodym densities $f = dP/d\mu$ and $g = dQ/d\mu$ (Bass (2024, Theorem 13.4), covering discrete, continuous, and mixed distributions), define $\mathop{\mathrm{KLIC}}\nolimits(f, g) \in [0, +\infty]$ by integrating over $S _ {f} = \lbrace x \in 𝒳 : f(x) \gt 0\rbrace$ with the conventions $0\log(0/g) := 0$ and $a\log(a/0) := +\infty$ for $a \gt 0$ (so $\mathop{\mathrm{KLIC}}\nolimits(f, g) = +\infty$ whenever $P(\lbrace x : g(x) = 0\rbrace) \gt 0$, i.e., $P \not\ll Q$). When $P \ll Q$, the bound $-\log u \ge 1 - u$ ($u \gt 0$) implies $(f\log(f/g)) _ {-} = f(\log(g/f)) _ {+} \le f(g/f) = g \in L^{1}(\mu)$, so the Lebesgue integral $\mathop{\mathrm{KLIC}}\nolimits(f, g) = \int _ {S _ {f}} f(x)\log\frac{f(x)}{g(x)}\thinspace d\mu(x) = \int _ {𝒳} \log\left(\frac{dP}{dQ}\right) dP \in [0, +\infty]$ is unconditionally well-defined without any moment or finite-entropy assumption and is invariant to the choice of dominating measure $\mu$; compare `hansen_2022_econometrics :: Definition (28.4 Kullback-Leibler information criterion and target T)`.

**Note.** Section 10.16 Kullback-Leibler Divergence. Source passage: Ch_10/Ch_10.md, lines 975-979; manuscript p. 213.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
