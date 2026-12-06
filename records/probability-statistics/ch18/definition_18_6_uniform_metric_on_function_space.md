[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.6 uniform metric on function space)

**Depends on:** Definition (18.6 stochastic process)

**Statement.**
Let $V$ denote the space of functions from $\Theta$ to $ℝ$. The random function $\nu _ {n}$ is an element of $V$. To measure the distance between two elements in $V$ we use the $\text{uniform}{ }^{2}$ metric

$$
    \rho\left(\nu _ {1}, \nu _ {2}\right)=\sup _ {\theta \in \Theta}\left\vert\nu _ {1}(\theta)-\nu _ {2}(\theta)\right\vert . \qquad (18.6)
$$

**Note (addendum).** Mathematical completion: On the space $ℝ^{\Theta}$ of all functions from an infinite set $\Theta$ to $ℝ$, $\sup _ {\theta \in \Theta}\vert\nu _ {1}(\theta) - \nu _ {2}(\theta)\vert$ can equal $+\infty$ (so $\rho$ is only an extended metric on $ℝ^{\Theta}$). To make $(V, \rho)$ a genuine metric space—and a complete Banach space under $\Vert\nu\Vert _ {\infty} = \sup _ {\theta \in \Theta}\vert\nu(\theta)\vert$—one restricts $V$ to the space $\ell^{\infty}(\Theta)$ of bounded functions $\nu : \Theta \to ℝ$ ($\sup _ {\theta \in \Theta}\vert\nu(\theta)\vert \lt \infty$; for $ℝ^{d}$-valued processes, $\ell^{\infty}(\Theta; ℝ^{d})$ with $\sup _ {\theta \in \Theta}\Vert\nu _ {1}(\theta) - \nu _ {2}(\theta)\Vert$). For $\nu _ {n}$ in (18.2), $\nu _ {n} \in \ell^{\infty}(\Theta)$ holds whenever $g$ admits an integrable finite envelope $G$ as in Definition 18.2 since $\sup _ {\theta \in \Theta}\vert\nu _ {n}(\theta)\vert \le n^{-1/2}\sum _ {i=1}^{n}(G(X _ {i}) + 𝔼[G(X _ {1})]) \lt \infty$; note also that $(\ell^{\infty}(\Theta), \rho)$ is non-separable whenever $\Theta$ is infinite. For the $[0, 1]$ specialization applied to partial-sum processes in nonstationary time series, see `hansen_2022_econometrics :: Definition (16.2 uniform metric)`.

**Note.** Footnote 2 notes that the uniform metric is an appropriate choice when $\nu _ {n}$ is asymptotically continuous, whereas processes with jumps require an alternative metric. Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 214-218; manuscript p. 364.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
