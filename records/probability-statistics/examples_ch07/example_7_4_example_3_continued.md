[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.4 Example 3 continued)

**Depends on:** Example (7.3 Example 3), Definition 7.2, Theorem 7.1

**Statement.**
Now return to Example 3 from Section 7.3. By Chebyshev's inequality and the assumption $\sigma _ {n}^{2} \rightarrow 0$

$$
    ℙ\left[\left\vert Z _ {n}-𝔼\left[Z _ {n}\right]\right\vert\gt\delta\right] \leq \frac{\sigma _ {n}^{2}}{\delta^{2}} \rightarrow 0 .
$$

This is the same as (7.1). Hence $\sigma _ {n}^{2} \rightarrow 0$ is sufficient for (7.1).

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼[Z _ {n}^{2}] \lt \infty$ (at least for all sufficiently large $n$) and ${\delta \gt 0}$, event inclusion $\lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta\rbrace \subseteq \lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \ge \delta\rbrace$ and `Theorem 7.1` yield $0 \le ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta] \le \sigma _ {n}^{2} / \delta^{2} \to 0$. Note that in (7.1) the target $c$ must not depend on $n$, so this establishes (7.1) for the centered sequence $Z _ {n} - 𝔼[Z _ {n}]$ with $c = 0$ (i.e., $Z _ {n} - 𝔼[Z _ {n}] \xrightarrow{p} 0$, as stated in `Theorem 7.2`); for the uncentered sequence $Z _ {n}$ to satisfy $Z _ {n} \xrightarrow{p} c$, one additionally needs $𝔼[Z _ {n}] \to c$ (in particular $𝔼[Z _ {n}] \to 0$ for $c = 0$ in `Example (7.3 Example 3)`).

**Note.** Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 120-126; manuscript p. 152.
