[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.6

**Depends on:** Definition 9.1

**Regime.** Sequence with a uniform bound on an absolute moment of some order r > 1.

**Delivers.** Uniform integrability.

**Statement.**
**Theorem 9.6** If for some $r\gt1, 𝔼\left\vert Z _ {n}\right\vert^{r} \leq C\lt\infty$, then $Z _ {n}$ is uniformly integrable.

**Proof.**
Fix ${\epsilon\gt0}$ and set $M \geq(C / \epsilon)^{1 /(r-1)}$. Then

$$
    \begin{aligned}
    𝔼\left[\left\vert Z _ {n}\right\vert \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right] & =𝔼\left[\frac{\left\vert Z _ {n}\right\vert^{r}}{\left\vert Z _ {n}\right\vert^{r-1}} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right] \cr
    & \leq \frac{𝔼\left[\left\vert Z _ {n}\right\vert^{r} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right]}{M^{r-1}} \cr
    & \leq \frac{𝔼\left\vert Z _ {n}\right\vert^{r}}{M^{r-1}} \cr
    & \leq \frac{C}{M^{r-1}} \cr
    & \leq \epsilon .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (division-free proof, $r \gt 1$ sharpness, and de la Vallée Poussin convex criterion): Here $𝔼\vert Z _ {n}\vert^{r} \le C \lt \infty$ means $\sup _ {n \ge 1} 𝔼\vert Z _ {n}\vert^{r} \le C$ for fixed $r \gt 1$ and $C \in [0, \infty)$ independent of $n$ (establishing $\sup _ {n \ge 1}$ uniform integrability, with $𝔼\vert Z _ {n}\vert \le C^{1/r} \lt \infty$ by Theorem 2.11; $\limsup _ {n \to \infty} 𝔼\vert Z _ {n}\vert^{r} \le C$ suffices for Definition 9.1's $\limsup$ form; cf. Billingsley (1999, Section 3) and `hansen_2022_econometrics :: Theorem 6.13`). To guard against $M = 0$ when $C = 0$ and division by ${0}$ on $\lbrace Z _ {n} = 0\rbrace$ in line 543, set $M \ge \max(1, (C/\epsilon)^{1/(r-1)}) \gt 0$ and use the multiplication bound $\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le M^{-(r-1)}\vert Z _ {n}\vert^{r}\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le M^{-(r-1)}\vert Z _ {n}\vert^{r}$, giving $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] \le CM^{-(r-1)} \le \epsilon$. Strict inequality $r \gt 1$ is sharp, since at $r = 1$ `Example (9.7 bounded means without moment convergence)` satisfies $𝔼\vert Z _ {n}\vert = 1$ for all $n$ yet fails uniform integrability. Exact necessity and sufficiency is given by the *de la Vallée Poussin theorem*: $\lbrace Z _ {n}\rbrace _ {n \ge 1}$ ($𝔼\vert Z _ {n}\vert \lt \infty$) is $\sup _ {n \ge 1}$-uniformly integrable if and only if there exists a nondecreasing convex function $\psi : [0, \infty) \to [0, \infty)$ with $\lim _ {x \to \infty} \psi(x)/x = \infty$ and $\sup _ {n \ge 1} 𝔼[\psi(\vert Z _ {n}\vert)] \lt \infty$ — *if*: $b(M) := \inf _ {x \gt M} \psi(x)/x \to \infty$ gives $\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le b(M)^{-1}\psi(\vert Z _ {n}\vert)$, so $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] \le b(M)^{-1}\sup _ {n \ge 1} 𝔼[\psi(\vert Z _ {n}\vert)] \to 0$; *only if*: pick integers $0 \lt M _ {1} \lt M _ {2} \lt \cdots$ with $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {k}\rbrace] \le 2^{-k}$ and set $\psi(x) := \int _ {0}^{x} \sum _ {k=1}^{\infty} \mathbb{1}\lbrace t \ge M _ {k}\rbrace\thinspace dt = \sum _ {k=1}^{\infty} (x - M _ {k}) _ {+}$, which is nondecreasing and convex with $\psi(x)/x \ge \frac{1}{2}\sum _ {k=1}^{\infty} \mathbb{1}\lbrace x/2 \ge M _ {k}\rbrace \to \infty$ while Theorem A.25 (MCT) gives $\sup _ {n \ge 1} 𝔼[\psi(\vert Z _ {n}\vert)] \le \sum _ {k=1}^{\infty} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {k}\rbrace] \le \sum _ {k=1}^{\infty} 2^{-k} = 1 \lt \infty$.

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 186-186; proof lines 539-551; manuscript p. 182.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L654-L734)
