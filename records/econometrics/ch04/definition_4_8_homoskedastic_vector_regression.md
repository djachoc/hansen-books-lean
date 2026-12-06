[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.8 homoskedastic vector regression)

**Depends on:** Assumption 4.3

**Statement.**
Write the homoskedastic linear regression model in vector format as

$$
    \begin{aligned}
    𝒀 & =𝑿 \beta+𝒆  \qquad (4.11)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[𝒆 \mid 𝑿] & =0  \qquad (4.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] & =𝑰 _ {n} \sigma^{2} . \qquad (4.13)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Equations (4.11)–(4.13) impose conditional first- and second-moment restrictions on $𝒆 \in ℝ^{n}$ given the entire $n \times k$ design matrix $𝑿$ ($𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s., with $0 \le \sigma^{2} \lt \infty$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event), without requiring the observations to be mutually independent or identically distributed beyond conditional uncorrelatedness $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ ($i \ne j$) and constant conditional variance $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma^{2}$.

**Note.** Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 342-360; manuscript p. 104.
