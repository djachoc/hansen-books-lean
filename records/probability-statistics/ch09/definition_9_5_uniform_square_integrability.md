[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Definition (9.5 uniform square integrability)

**Depends on:** Definition 9.1

**Statement.**
We can apply uniform integrability to powers of random variables. In particular we say $Z _ {n}$ is **uniformly square integrable** if $\left\vert Z _ {n}\right\vert^{2}$ is uniformly integrable, thus if

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\vert Z _ {n}\right\vert^{2} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert^{2}\gt M\right\rbrace\right]=0 . \qquad (9.9)
$$

**Note (addendum).** Mathematical completion: Requiring $𝔼[Z _ {n}^{2}] \lt \infty$ for all $n \ge 1$ makes (9.9) equivalent to $\lim _ {M \to \infty} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert^{2}\mathbb{1}\lbrace\vert Z _ {n}\vert^{2} \gt M\rbrace] = 0$ (and since $\lbrace\vert Z _ {n}\vert^{2} \gt M\rbrace = \lbrace\vert Z _ {n}\vert \gt \sqrt{M}\rbrace$, thresholding $\vert Z _ {n}\vert^{2}$ or $\vert Z _ {n}\vert$ is equivalent). Uniform square integrability implies uniform $L^{2}$-boundedness $\sup _ {n \ge 1} 𝔼[Z _ {n}^{2}] =: C \lt \infty$, uniform integrability of $\lbrace Z _ {n}\rbrace$ itself (by Theorem 9.6 with $r = 2$, or directly from $\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le \vert Z _ {n}\vert^{2}\mathbb{1}\lbrace\vert Z _ {n}\vert^{2} \gt M\rbrace$ for $M \ge 1$), and automatic uniform square integrability of the centered sequence $\lbrace Z _ {n} - 𝔼[Z _ {n}]\rbrace$ since $(𝔼[Z _ {n}])^{2} \le C$ (Theorem 2.11) gives $(Z _ {n} - 𝔼[Z _ {n}])^{2} \le 2Z _ {n}^{2} + 2C$ and hence $(Z _ {n} - 𝔼[Z _ {n}])^{2}\mathbb{1}\lbrace(Z _ {n} - 𝔼[Z _ {n}])^{2} \gt M\rbrace \le 4Z _ {n}^{2}\mathbb{1}\lbrace Z _ {n}^{2} \gt M/4\rbrace$ for all $M \gt 4C$.

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 188-192; manuscript p. 182.
