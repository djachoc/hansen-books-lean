[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.8

**Depends on:** Definition 6.2

**Regime.** A distributional limit for the square-root-n estimation error and continuous differentiability near the parameter. No moment condition.

**Delivers.** First-order distributional limit for the transformed estimator and its covariance when the input limit is normal.

**Statement.**
**Theorem 6.8 Delta Method**. Let $\mu \in ℝ^{k}$ and $g(u): ℝ^{k} \rightarrow ℝ^{q}$. If $\sqrt{n}(\widehat{\mu}-\mu) \xrightarrow[d]{ } \xi$, where $g(u)$ is continuously differentiable in a neighborhood of $\mu$, then as $n \rightarrow$ $\infty$

$$
    \sqrt{n}(g(\widehat{\mu})-g(\mu)) \underset{d}{\longrightarrow} 𝑮^{\prime} \xi \qquad (6.4)
$$

where $𝑮(u)=\frac{\partial}{\partial u} g(u)^{\prime}$ and $𝑮=𝑮(\mu)$. In particular, if $\xi \sim \mathrm{N}(0, 𝑽)$ then as $n \rightarrow \infty$

$$
    \sqrt{n}(g(\widehat{\mu})-g(\mu)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑮^{\prime} 𝑽 𝑮\right) . \qquad (6.5)
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (sharp differentiability and omitted proof of Delta Method): Let $\mu \in U \subseteq ℝ^{k}$ ($U$ open, $k, q \ge 1$), let $\widehat{\mu} = \widehat{\mu} _ {n}$ and $\xi$ be $ℝ^{k}$-valued random vectors, and let $g : U \to ℝ^{q}$ (extended Borel-measurably outside $U$ if $U \subsetneq ℝ^{k}$) have transposed Jacobian $𝑮(u) = \frac{\partial}{\partial u}g(u)^{\prime} \in ℝ^{k \times q}$ with $(a, j)$ entry $\partial g _ {j}(u)/\partial u _ {a}$, so $𝑮^{\prime} = Dg(\mu) \in ℝ^{q \times k}$. Continuous differentiability on an open neighborhood $U$ of $\mu$ can be weakened to total (Fréchet) differentiability of $g$ at the single point $\mu$, i.e., $g(\mu + h) - g(\mu) - 𝑮^{\prime}h = o(\Vert h\Vert)$ as $h \to 0$ (van der Vaart (1998, Theorem 3.1), which holds whenever partial derivatives exist near $\mu$ and are continuous at $\mu$ alone), whereas existence of partial derivatives at $\mu$ alone fails: for $g(u _ {1}, u _ {2}) = u _ {1}^{2}u _ {2}/(u _ {1}^{2} + u _ {2}^{2})$ ($g(0) = 0$) and $\sqrt{n}\widehat{\mu} _ {n} = \xi \sim \mathrm{N}(0, 𝑰 _ {2})$, $𝑮(0) = 𝟎$ yet $\sqrt{n}g(\widehat{\mu} _ {n}) = \xi _ {1}^{2}\xi _ {2}/(\xi _ {1}^{2} + \xi _ {2}^{2}) \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0$. *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 8.8`): Since $\sqrt{n}(\widehat{\mu} _ {n} - \mu) \xrightarrow{d} \xi$ and $n^{-1/2} \to 0$, Slutsky's lemma (`hansen_2022_probabilitystatistics :: Theorem 8.7`) gives $\widehat{\mu} _ {n} - \mu = n^{-1/2}\sqrt{n}(\widehat{\mu} _ {n} - \mu) \xrightarrow{p} 0$, so $ℙ[\widehat{\mu} _ {n} \in B(\mu, r _ {0})] \to 1$ for any open ball $B(\mu, r _ {0}) \subseteq U$. Under $g \in C^{1}(B(\mu, r _ {0}))$, applying the scalar Mean Value Theorem row-by-row on $\lbrace\widehat{\mu} _ {n} \in B(\mu, r _ {0})\rbrace$ gives $g _ {j}(\widehat{\mu} _ {n}) - g _ {j}(\mu) = \nabla g _ {j}(\mu _ {n,j}^{\ast})^{\prime}(\widehat{\mu} _ {n} - \mu)$ at distinct segment points $\mu _ {n,j}^{\ast}$ ($1 \le j \le q$) with $\Vert\mu _ {n,j}^{\ast} - \mu\Vert \le \Vert\widehat{\mu} _ {n} - \mu\Vert \xrightarrow{p} 0$, stacking to $\sqrt{n}(g(\widehat{\mu} _ {n}) - g(\mu)) = (𝑮 + 𝑨 _ {n})^{\prime}\sqrt{n}(\widehat{\mu} _ {n} - \mu)$ where $\Vert 𝑨 _ {n}\Vert \le \sum _ {j=1}^{q}\sup _ {\Vert v-\mu\Vert \le \Vert\widehat{\mu} _ {n}-\mu\Vert}\Vert\nabla g _ {j}(v) - \nabla g _ {j}(\mu)\Vert \xrightarrow{p} 0$ by `Theorem 6.6`. Equivalently and measurably under Fréchet differentiability at $\mu$ alone, define $R : ℝ^{k} \to ℝ^{q}$ by $R(0) = 0$, $R(h) = \Vert h\Vert^{-1}(g(\mu + h) - g(\mu) - 𝑮^{\prime}h)$ for $h \in (U - \mu) \setminus \lbrace0\rbrace$, and $R(h) = 0$ otherwise; $R$ is continuous at ${0}$, so `Theorem 6.6` gives $R(\widehat{\mu} _ {n} - \mu) \xrightarrow{p} 0$, and on $\lbrace\widehat{\mu} _ {n} \in U\rbrace$ (probability ${1} - o(1){}$), $\sqrt{n}(g(\widehat{\mu} _ {n}) - g(\mu)) = 𝑮^{\prime}\sqrt{n}(\widehat{\mu} _ {n} - \mu) + \Vert\sqrt{n}(\widehat{\mu} _ {n} - \mu)\Vert\thinspace R(\widehat{\mu} _ {n} - \mu) \xrightarrow{d} 𝑮^{\prime}\xi + \Vert\xi\Vert \cdot 0 = 𝑮^{\prime}\xi$ by `Theorem 6.7` and Slutsky's lemma, proving (6.4). When $\xi \sim \mathrm{N}(0, 𝑽)$ ($𝑽 \ge 0$), `hansen_2022_probabilitystatistics :: Theorem 5.15` gives $𝑮^{\prime}\xi \sim \mathrm{N}(0, 𝑮^{\prime}𝑽𝑮)$, proving (6.5) (including singular or zero $𝑮^{\prime}𝑽𝑮$).

**Note.** Section 6.5 Continuous Mapping Theorem and Delta Method. Source passage: Ch_06/Ch_06.md, lines 95-105; manuscript p. 159.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L390-L413)
