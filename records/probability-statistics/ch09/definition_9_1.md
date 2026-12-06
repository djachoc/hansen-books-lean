[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Definition 9.1

**Depends on:** Definition (9.5 integrable random variable)

**Statement.**
**Definition 9.1** The sequence of random variables $Z _ {n}$ is **uniformly integrable** as $n \rightarrow \infty$ if

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\vert Z _ {n}\right\vert \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right]=0 .
$$

**Note (addendum).** Mathematical completion: Because Definition 9.1 writes $\limsup _ {n \to \infty}$ rather than $\sup _ {n \ge 1}$ (matching `hansen_2022_econometrics :: Definition 6.4`), one must implicitly require every $Z _ {n}$ to be individually integrable ($𝔼\vert Z _ {n}\vert \lt \infty$ for all $n \ge 1$) to match standard measure-theoretic uniform integrability (`MeasureTheory.UniformIntegrable` in `Mathlib`, $\lim _ {M \to \infty} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 0$; cf. Billingsley (1999, Section 3)): without individual integrability, $Z _ {1} \sim \mathrm{Cauchy}(0, 1)$ and $Z _ {n} = 0$ ($n \ge 2$) satisfies $\limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 0$ for all $M$ even though $𝔼\vert Z _ {1}\vert = \infty$ (breaking Theorem 9.7's proof bound and finite-sample means in `Result (9.5 weak law under uniform integrability)`). When $𝔼\vert Z _ {n}\vert \lt \infty$ for every $n \ge 1$, the $\limsup _ {n \to \infty}$ and $\sup _ {n \ge 1}$ definitions coincide: given ${\epsilon \gt 0}$, pick $M _ {1}$ and $N$ so $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {1}\rbrace] \lt \epsilon$ for $n \gt N$, and by `Definition (9.5 integrable random variable)` pick $M _ {2} \ge M _ {1}$ so $\max _ {1 \le k \le N} 𝔼[\vert Z _ {k}\vert\mathbb{1}\lbrace\vert Z _ {k}\vert \gt M _ {2}\rbrace] \lt \epsilon$, giving $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] \lt \epsilon$ for all $M \ge M _ {2}$. Moreover, on a common probability space $(\Omega, ℱ, ℙ)$, Davidson (1994, Theorem 12.9) proves that $\sup _ {n \ge 1}$ uniform integrability holds if and only if (i) $\sup _ {n \ge 1} 𝔼\vert Z _ {n}\vert \lt \infty$ and (ii) uniform absolute continuity $\lim _ {\delta \downarrow 0} \sup _ {ℙ(A) \le \delta} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1} _ {A}] = 0$ (using $𝔼[\vert Z _ {n}\vert\mathbb{1} _ {A}] \le Mℙ(A) + 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace]$ and Markov's inequality $ℙ[\vert Z _ {n}\vert \gt M] \le (\sup _ {k} 𝔼\vert Z _ {k}\vert)/M$ from Theorem 7.3).

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 176-180; manuscript p. 182.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
