[Econometrics: records](../README.md) / [`ch24`](README.md)

### Result (24.4 monotone equivariance of conditional quantiles)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Regime.** arbitrary joint distribution of (Y_1, X) with uniquely defined conditional quantiles; nondecreasing transformation phi

**Delivers.** equivariance identity Q_tau[phi(Y_1) &#124; X = x] = phi(Q_tau[Y_1 &#124; X = x]) for conditional quantiles

**Statement.**
A useful feature of quantile regression is that it is equivariant to monotone transformations. If $Y _ {2}=$ $\phi\left(Y _ {1}\right)$ where $\phi(y)$ is nondecreasing then $ℚ _ {\tau}\left[Y _ {2} \mid X=x\right]=\phi\left(ℚ _ {\tau}\left[Y _ {1} \mid X=x\right]\right)$. Alternatively, if $q _ {\tau}^{1}(x)$ and $q _ {\tau}^{2}(x)$ are the quantile functions of $Y _ {1}$ and $Y _ {2}$ then $q _ {\tau}^{2}(x)=\phi\left(q _ {\tau}^{1}(x)\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof and exact left-continuity hypothesis): Under the generalized conditional quantile $ℚ _ {\tau}[W \mid X = x] := \inf\lbrace w \in ℝ : ℙ[W \le w \mid X = x] \ge \tau\rbrace$ for $\tau \in (0, 1)$, being nondecreasing alone is *insufficient* without **left-continuity** of $\phi$: for $Y _ {1} \mid X = x \sim \mathrm{Uniform}[0, 1]$, $\tau = 0.5$, and the right-continuous nondecreasing step function $\phi(y) = \mathbb{1}\lbrace y \ge 0.5\rbrace$, we have $\phi(ℚ _ {0.5}[Y _ {1} \mid X = x]) = \phi(0.5) = 1$, whereas $Y _ {2} = \phi(Y _ {1}) \sim \mathrm{Bernoulli}(0.5)$ has $ℚ _ {0.5}[Y _ {2} \mid X = x] = 0 \ne 1$ (moreover, under `Definition 24.2`'s equation $ℙ[Y _ {2} \le q \mid X = x] = \tau$, even continuous flat transformations such as $\phi(y) = \max(y, 0.7)$ create an atom $ℙ[Y _ {2} = 0.7 \mid X = x] = 0.7 \ne 0.5$ so strict monotonicity of $\phi$ on the conditional support is needed). *Proof for nondecreasing left-continuous* $\phi : ℝ \to ℝ$ (`hansen_2022_probabilitystatistics :: Result (11.13 quantile equivariance)`; Koenker (2005, Theorem 2.2)): Fix $\tau \in (0, 1)$, write $ℙ _ {x}(\cdot) := \kappa _ {Y _ {1} \mid X}(x, \cdot)$, and set $q _ {1} := ℚ _ {\tau}[Y _ {1} \mid X = x]$ and $q _ {2} := ℚ _ {\tau}[\phi(Y _ {1}) \mid X = x]$. Since $Y _ {1} \le q _ {1} \implies \phi(Y _ {1}) \le \phi(q _ {1})$, we have $ℙ _ {x}[\phi(Y _ {1}) \le \phi(q _ {1})] \ge ℙ _ {x}[Y _ {1} \le q _ {1}] \ge \tau$, whence $q _ {2} \le \phi(q _ {1})$. Conversely, fix any $z \lt \phi(q _ {1})$ and let $S _ {z} := \lbrace y \in ℝ : \phi(y) \le z\rbrace$. If $S _ {z} = \emptyset$, then $ℙ _ {x}[\phi(Y _ {1}) \le z] = 0 \lt \tau$. If $S _ {z} \ne \emptyset$, monotonicity of $\phi$ implies $y \lt q _ {1}$ for all $y \in S _ {z}$, so $y^{\ast} := \sup S _ {z} \le q _ {1}$ is finite, and left-continuity of $\phi$ at $y^{\ast}$ gives $\phi(y^{\ast}) \le z \lt \phi(q _ {1})$, whence $y^{\ast} \lt q _ {1}$ and $S _ {z} = (-\infty, y^{\ast}]$; therefore $ℙ _ {x}[\phi(Y _ {1}) \le z] = ℙ _ {x}[Y _ {1} \le y^{\ast}] \lt \tau$ by definition of $q _ {1}$. Since $ℙ _ {x}[\phi(Y _ {1}) \le z] \lt \tau$ for all $z \lt \phi(q _ {1})$, $q _ {2} \ge \phi(q _ {1})$, proving $q _ {2} = \phi(q _ {1})$ (for $\phi(y) = \log y$ defined on $(0, \infty)$, require $ℙ[Y _ {1} \gt 0 \mid X = x] = 1$, on which $\log$ is continuous and strictly increasing).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 173-173; manuscript p. 794.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L100-L115)
