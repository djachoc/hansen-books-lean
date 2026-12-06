[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.13

**Depends on:** Definition (9.8 Edgeworth expansion)

**Regime.** An Edgeworth expansion for T through order 1/a_n and a difference X − T of order o_p(1/a_n). No moment condition is stated.

**Delivers.** Claimed transfer of the first Edgeworth correction from T to X.

**Statement.**
**Theorem 9.13** Suppose the distribution of a random variable $T$ has the Edgeworth expansion

$$
    ℙ[T \leq x]=\Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right)
$$

and a random variable $X$ satisfies $X=T+o _ {p}\left(a _ {n}^{-1}\right)$. Then $X$ has the Edgeworth expansion

$$
    ℙ[X \leq x]=\Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right) .
$$

**Proof.**
To prove this result, the assumption $X=T+o _ {p}\left(a _ {n}^{-1}\right)$ means that for any ${\epsilon\gt0}$ there is $n$ sufficiently large such that $ℙ\left[\vert X-T\vert\gt a _ {n}^{-1} \epsilon\right] \leq \epsilon$. Then

$$
    \begin{aligned}
    ℙ[X \leq x] & \leq ℙ\left[X \leq x,\vert X-T\vert \leq a _ {n}^{-1} \epsilon\right]+\epsilon \cr
    & \leq ℙ\left[T \leq x+a _ {n}^{-1} \epsilon\right]+\epsilon \cr
    & =\Phi\left(x+a _ {n}^{-1} \epsilon\right)+a _ {n}^{-1} p _ {1}\left(x+a _ {n}^{-1} \epsilon\right) \phi\left(x+a _ {n}^{-1} \epsilon\right)+\epsilon+o\left(a _ {n}^{-1}\right) \cr
    & \leq \Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+\frac{a _ {n}^{-1} \epsilon}{\sqrt{2 \pi}}+\epsilon+o\left(a _ {n}^{-1}\right) \cr
    & \leq \Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right)
    \end{aligned}
$$

the last inequality since $\epsilon$ is arbitrary. Similarly, $ℙ[X \leq x] \geq \Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right)$.

**Note (printed slip).** The last lower bound prints $n^{-1/2}$ where the statement and upper bound use $a _ n^{-1}$.

**Note (addendum).** Both the theorem and proof fail under $X - T = o _ p(a _ n^{-1})$ alone: in the proof, $+\epsilon$ (bounding $ℙ[\vert X-T\vert \gt a _ n^{-1}\epsilon]$) is absorbed into $o(a _ n^{-1})$, which requires $ℙ[\vert X-T\vert \gt a _ n^{-1}\epsilon] = o(a _ n^{-1})$ for every ${\epsilon \gt 0}$ (with $a _ n \to \infty$), not merely $o(1)$. For example, if $T \sim \mathrm{N}(0,1)$ and $X = T + B _ n$ where $B _ n \sim \mathrm{Bernoulli}(a _ n^{-1/2})$ is independent of $T$, then $X - T = o _ p(a _ n^{-1})$ as $a _ n \to \infty$, yet $ℙ[X \leq 0] - \Phi(0) = -(\Phi(0)-\Phi(-1))a _ n^{-1/2}$ is not $o(a _ n^{-1})$.

**Note (addendum).** Mathematical completion (counterexample to bare $o _ {p}(a _ {n}^{-1})$ and complete uniform Edgeworth transfer proof): Assume $a _ {n} \gt 0$ with $a _ {n} \to \infty$ as $n \to \infty$ (note also two prose/proof typos: line 385 writes $O _ {p}(a _ {n})$ and $O(a _ {n})$ instead of $o _ {p}(a _ {n}^{-1})$ and $o(a _ {n}^{-1})$, and line 411 writes $n^{-1/2}$ for $a _ {n}^{-1}$). Crucially, as stated under `Definition (8.14 little o in probability)`, $X _ {n} = T _ {n} + o _ {p}(a _ {n}^{-1})$ means only $ℙ[\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon] = o(1)$, under which Theorem 9.13 is *false* (in line 406, the additive $+\epsilon = O(1)$ cannot be absorbed into $o(a _ {n}^{-1})$!): take $a _ {n} = \sqrt{n}$, $T _ {n} \sim \mathrm{N}(0, 1)$ ($p _ {1} \equiv 0$), and $X _ {n} = T _ {n} + \sqrt{n}B _ {n}$ with $B _ {n} \sim \mathrm{Bernoulli}(n^{-1/2})$ independent of $T _ {n}$; then $ℙ[\sqrt{n}\vert X _ {n} - T _ {n}\vert \gt \epsilon] = n^{-1/2} \to 0$ so $X _ {n} - T _ {n} = o _ {p}(n^{-1/2})$, yet $ℙ[X _ {n} \le 0] = \frac{1}{2}(1 - n^{-1/2}) + n^{-1/2}\Phi(-\sqrt{n}) = \Phi(0) - \frac{1}{2}n^{-1/2} + O(e^{-n/2}) \ne \Phi(0) + o(n^{-1/2})$! Following Hall (1992, Section 2.7) (cf. `hansen_2022_econometrics :: Theorem 7.15` and `hansen_2022_econometrics :: Theorem 10.15`), strengthen the perturbation hypothesis to the tail-probability bound $\delta _ {n}(\epsilon) := ℙ[\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon] = o(a _ {n}^{-1})$ for every fixed ${\epsilon \gt 0}$ (which holds by Markov's inequality Theorem 7.3 whenever $𝔼\vert a _ {n}(X _ {n} - T _ {n})\vert^{r} = o(a _ {n}^{-1})$ for some $r \gt 0$), and assume $p _ {1}$ is a polynomial (so $g _ {1}(u) := p _ {1}(u)\phi(u)$ is globally Lipschitz with $L := \sup _ {u \in ℝ} \vert g _ {1}'(u)\vert \lt \infty$, supplying the variation term omitted in line 406) and $r _ {n} := \sup _ {y \in ℝ} \vert ℙ[T _ {n} \le y] - \Phi(y) - a _ {n}^{-1}g _ {1}(y)\vert = o(a _ {n}^{-1})$. *Complete proof*: For any ${\epsilon \gt 0}$ and $x \in ℝ$, $\lbrace X _ {n} \le x\rbrace \subseteq \lbrace T _ {n} \le x + a _ {n}^{-1}\epsilon\rbrace \cup \lbrace\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon\rbrace$ and $\lbrace T _ {n} \le x - a _ {n}^{-1}\epsilon\rbrace \subseteq \lbrace X _ {n} \le x\rbrace \cup \lbrace\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon\rbrace$, while the Mean Value Theorem (Theorem A.14) gives $\vert\Phi(x \pm a _ {n}^{-1}\epsilon) - \Phi(x)\vert \le (\epsilon/\sqrt{2\pi})a _ {n}^{-1}$ and $a _ {n}^{-1}\vert g _ {1}(x \pm a _ {n}^{-1}\epsilon) - g _ {1}(x)\vert \le L\epsilon a _ {n}^{-2}$. Hence $\sup _ {x \in ℝ} \vert ℙ[X _ {n} \le x] - \Phi(x) - a _ {n}^{-1}g _ {1}(x)\vert \le (\epsilon/\sqrt{2\pi})a _ {n}^{-1} + L\epsilon a _ {n}^{-2} + r _ {n} + \delta _ {n}(\epsilon)$; multiplying by $a _ {n}$, taking $\limsup _ {n \to \infty}$, and letting ${\epsilon \downarrow 0}$ yields $\lim _ {n \to \infty} a _ {n}\sup _ {x \in ℝ} \vert ℙ[X _ {n} \le x] - \Phi(x) - a _ {n}^{-1}p _ {1}(x)\phi(x)\vert = 0$.

**Note.** The inequality argument directly follows the theorem and ends with the lower bound just before Section 9.10. Section 9.9 Edgeworth Expansion for Smooth Function Model. Source passage: Ch_09/Ch_09.md, lines 387-397; proof lines 399-411; manuscript p. 187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L942-L1089)
