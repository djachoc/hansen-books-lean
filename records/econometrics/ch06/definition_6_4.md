[Econometrics: records](../README.md) / [`ch06`](README.md)

### Definition 6.4

**Depends on:** none

**Statement.**
**Definition 6.4** The random vector $Z _ {n}$ is **uniformly integrable** as $n \rightarrow \infty$ if

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\Vert Z _ {n}\right\Vert \mathbb{1}\left\lbrace\left\Vert Z _ {n}\right\Vert\gt M\right\rbrace\right]=0 .
$$

**Note (addendum).** Mathematical completion: Because `Definition 6.4` writes $\limsup _ {n \to \infty}$ rather than $\sup _ {n \ge 1}$, one must implicitly require every $Z _ {n} \in ℝ^{k}$ ($k \ge 1$) to be integrable ($𝔼\Vert Z _ {n}\Vert \lt \infty$ for all $n \ge 1$) to match standard uniform integrability (`MeasureTheory.UniformIntegrable` in `Mathlib`), $\lim _ {M \to \infty} \sup _ {n \ge 1} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] = 0$ (cf. `hansen_2022_probabilitystatistics :: Definition 9.1`): without individual integrability, $Z _ {1} \sim \mathrm{Cauchy}(0, 1)$ and $Z _ {n} = 0$ ($n \ge 2$) satisfies $\limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 0$ despite $𝔼\vert Z _ {1}\vert = \infty$. When $𝔼\Vert Z _ {n}\Vert \lt \infty$ for every $n \ge 1$, the $\limsup _ {n \to \infty}$ and $\sup _ {n \ge 1}$ criteria coincide (since finitely many initial terms satisfy $\lim _ {M \to \infty} \max _ {1 \le n \le N} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] = 0$ by `hansen_2022_probabilitystatistics :: Theorem A.26`), imply $\sup _ {n \ge 1} 𝔼\Vert Z _ {n}\Vert \le M _ {0} + 1 \lt \infty$ once $\sup _ {n} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M _ {0}\rbrace] \le 1$, and hold in $ℝ^{k}$ if and only if each coordinate sequence $(Z _ {n,j}) _ {n \ge 1}$ ($j = 1, \dots, k$) is uniformly integrable (via $\vert Z _ {n,j}\vert\mathbb{1}\lbrace\vert Z _ {n,j}\vert \gt M\rbrace \le \Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace \le \sqrt{k}\sum _ {\ell=1}^{k} \vert Z _ {n,\ell}\vert\mathbb{1}\lbrace\vert Z _ {n,\ell}\vert \gt M/\sqrt{k}\rbrace$).

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 183-187; manuscript p. 161.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
