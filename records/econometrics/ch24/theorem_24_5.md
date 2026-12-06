[Econometrics: records](../README.md) / [`ch24`](README.md)

### Theorem 24.5

**Depends on:** Result (24.4 monotone equivariance of conditional quantiles), Definition (24.11 quantile treatment effect and quantile regression derivative), Assumption 24.1

**Regime.** inherited: Assumption 24.1

**Delivers.** exact identification identity D_tau(x) = Q_tau(x) equating the conditional quantile regression difference to the quantile treatment effect

**Statement.**
**Theorem 24.5 Quantile Causal Effect** If Assumption 24.1 holds then $D _ {\tau}(x)=$ $Q _ {\tau}(x)$, the quantile regression derivative equals the quantile treatment effect.

**Proof.**
By the definition of the quantile treatment effect, monotonicity of causal effect (Assumption 24.1.2), definition of the causal effect, monotonicity of the treatment response (Assumption 24.1.3), and the definition of the quantile regression function, we find that

$$
    \begin{aligned}
    Q _ {\tau}(x) & =ℚ _ {\tau}[C(X, U) \mid X=x] \cr
    & =C\left(x, ℚ _ {\tau}[U \mid X=x]\right) \cr
    & =h\left(1, x, ℚ _ {\tau}[U \mid X=x]\right)-h\left(0, x, ℚ _ {\tau}[U \mid X=x]\right) \cr
    & =ℚ _ {\tau}[h(1, X, U) \mid X=x]-ℚ _ {\tau}[h(0, X, U) \mid X=x] \cr
    & =q _ {\tau}(1, x)-q _ {\tau}(0, x) \cr
    & =D _ {\tau}(x)
    \end{aligned}
$$

as claimed.

**Note (addendum).** Mathematical completion: Assume $\tau \in (0, 1)$, overlap $0 \lt ℙ[D = 1 \mid X = x] \lt 1$, Borel measurability of $h$, and nondecreasing functions $u \mapsto C(x, u)$ and $u \mapsto h(d, x, u)$ ($d \in \lbrace0, 1\rbrace$), with no continuity requirement, under the generalized conditional quantile $ℚ _ {\tau}[W \mid \cdot] = \inf\lbrace w \in ℝ : ℙ[W \le w \mid \cdot] \ge \tau\rbrace$ (without left-continuity the book's second and fourth equalities can fail, e.g. for $U \sim \mathrm{Uniform}[0, 1] \perp (D, X)$, $h(0, x, u) = 0$, $h(1, x, u) = \mathbb{1}\lbrace u \ge 0.5\rbrace$ at $\tau = 0.5$, although the theorem still holds there with $D _ {\tau}(x) = Q _ {\tau}(x) = 0$, while omitting part 2 of `Assumption 24.1` falsifies the theorem for $h(0, x, u) = 2u$, $h(1, x, u) = u + 1$, where $D _ {\tau}(x) = 1 - \tau \ne \tau = Q _ {\tau}(x)$ for ${\tau \ne 0.5}$). In the proof display, lines 2 and 4 apply `Result (24.4 monotone equivariance of conditional quantiles)` conditionally on $X = x$ to $u \mapsto C(x, u)$ and $u \mapsto h(d, x, u)$. Without left-continuity, lines 2–4 are replaced by the following lemma. Let $q := ℚ _ {\tau}[U \mid X = x]$ and $F := F _ {U \mid X}(\cdot \mid x)$, so $F(u) \lt \tau$ for $u \lt q$ and $F(q-) \le \tau \le F(q)$. Then every nondecreasing $\varphi : ℝ \to ℝ$ has $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q)$ if $F(q-) \lt \tau$, because $ℙ[\varphi(U) \le \varphi(q) \mid X = x] \ge F(q) \ge \tau$ while for $z \lt \varphi(q)$ we have $\lbrace\varphi(U) \le z\rbrace \subset \lbrace U \lt q\rbrace$, of conditional probability $F(q-) \lt \tau$. It has $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q-)$ if $F(q-) = \tau$, because $ℙ[\varphi(U) \le \varphi(q-) \mid X = x] \ge F(q-) = \tau$ while each $z \lt \varphi(q-)$ admits $u _ {0} \lt q$ with $\varphi(u _ {0}) \gt z$, so $\lbrace\varphi(U) \le z\rbrace \subset \lbrace U \lt u _ {0}\rbrace$, of conditional probability at most $F(u _ {0}) \lt \tau$. Which case applies depends only on $F$, and both values are additive in $\varphi$. With $h(1, x, \cdot) = h(0, x, \cdot) + C(x, \cdot)$ and line 5, this gives $D _ {\tau}(x) = ℚ _ {\tau}[h(1, x, U) \mid X = x] - ℚ _ {\tau}[h(0, x, U) \mid X = x] = ℚ _ {\tau}[C(x, U) \mid X = x] = Q _ {\tau}(x)$. For line 5 ($ℚ _ {\tau}[h(d, X, U) \mid X = x] = q _ {\tau}(d, x){}$), for each $d \in \lbrace0, 1\rbrace$ and $y \in ℝ$, on $\lbrace D = d, X = x\rbrace$ we have $Y = h(D, X, U) = h(d, x, U)$, and conditional independence $D \perp U \mid X$ (part 4 of `Assumption 24.1`) with $ℙ[D = d \mid X = x] \gt 0$ gives $ℙ[h(D, X, U) \le y \mid D = d, X = x] = ℙ[h(d, x, U) \le y \mid D = d, X = x] = ℙ[h(d, x, U) \le y \mid X = x]$; equality of the conditional CDFs for all $y \in ℝ$ implies $q _ {\tau}(d, x) = ℚ _ {\tau}[h(d, x, U) \mid X = x]$ (compare Chernozhukov and Hansen (2005, Theorem 1) and Jin et al. (2026, Proposition 2.1)).

**Note.** In the proof display, passing from $ℚ _ {\tau}[h(d, X, U) \mid X=x]$ to $q _ {\tau}(d, x)=ℚ _ {\tau}[h(D, X, U) \mid D=d, X=x]$ uses conditional independence of $D$ and $U$ given $X$ (Assumption 24.1.4). Section 24.11 Quantile Causal Effects. Source passage: Ch_24/Ch_24.md, lines 518-518; proof lines 722-735; manuscript p. 804.

**Note (references).** (1) Chernozhukov, Victor and Christian B. Hansen (2005): “An IV model of quantile treatment effects,” *Econometrica*, 73, 245-261. · [DOI 10.1111/j.1468-0262.2005.00570.x](https://doi.org/10.1111/j.1468-0262.2005.00570.x) (2) Jin, Zequn, Gaoqian Xu, Zixin Yang, and Zhengyu Zhang (2026): “Uniform inference on quantile effects under network interference,” arXiv:2608.22286 [econ.EM]. · [DOI 10.48550/arXiv.2608.22286](https://doi.org/10.48550/arXiv.2608.22286)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L612-L669)
