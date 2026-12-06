[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Definition (9.5 integrable random variable)

**Depends on:** none

**Statement.**
A random variable $X$ is said to be **integrable** if $𝔼\vert X\vert=\int _ {-\infty}^{\infty}\vert x\vert d F\lt\infty$, or equivalently if

$$
    \lim _ {M \rightarrow \infty} 𝔼[\vert X\vert \mathbb{1}\lbrace\vert X\vert\gt M\rbrace]=\lim _ {M \rightarrow \infty} \int _ {M}^{\infty}\vert x\vert d F=0 .
$$

**Note (printed slip).** The display prints $\int _ M^\infty \vert x\vert\thinspace dF$ for $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert\gt M\rbrace]$, omitting the lower tail; read $\int _ {\vert x\vert\gt M} \vert x\vert\thinspace dF$.

**Note (addendum).** Mathematical completion: Note a printed domain slip in the displayed integral on line 171: $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace]$ equals the *two-sided* tail integral $\int _ {\lbrace\vert x\vert \gt M\rbrace} \vert x\vert\thinspace dF(x) = \int _ {(-\infty, -M) \cup (M, \infty)} \vert x\vert\thinspace dF(x)$, not the upper-tail integral $\int _ {M}^{\infty} \vert x\vert\thinspace dF(x)$ alone (for $X = -\vert Y\vert$ with $Y \sim \mathrm{Cauchy}(0, 1)$, $\int _ {M}^{\infty} \vert x\vert\thinspace dF(x) = 0$ for every $M \gt 0$ even though $𝔼\vert X\vert = \infty$). With the two-sided tail $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace]$ for real-valued $X$ ($ℙ[\vert X\vert \lt \infty] = 1$), both directions of the equivalence hold: if $𝔼\vert X\vert \lt \infty$, then along any $M _ {k} \to \infty$, $0 \le \vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {k}\rbrace \le \vert X\vert$ and $\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {k}\rbrace \to 0$ pointwise everywhere, so the Dominated Convergence Theorem (Theorem A.26) yields $\lim _ {M \to \infty} 𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace] = 0$; conversely, if $\lim _ {M \to \infty} 𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace] = 0$, choosing $M _ {0} \in [0, \infty)$ with $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {0}\rbrace] \le 1$ gives $\vert X\vert = \vert X\vert\mathbb{1}\lbrace\vert X\vert \le M _ {0}\rbrace + \vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {0}\rbrace \le M _ {0} + \vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {0}\rbrace$ and hence $𝔼\vert X\vert \le M _ {0} + 1 \lt \infty$.

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 168-172; manuscript p. 182.
