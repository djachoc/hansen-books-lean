[Econometrics: records](../README.md) / [`ch22`](README.md)

### Theorem 22.5

**Depends on:** Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), Theorem 22.4, hansen_2022_probabilitystatistics :: Theorem 18.5

**Regime.** Conditions of Theorem 22.4 with local Lipschitz Assumption 4 replaced by local $L^2$ modulus bound $\left(𝔼[\sup _ {\Vert\theta - \theta _ 1\Vert \lt \delta} \Vert\psi(Y, X, \theta) - \psi(Y, X, \theta _ 1)\Vert^2]\right)^{1/2} \le C\delta^\psi$ for $C \lt \infty$ and ${0 \lt \psi \lt \infty}$; inherited: Theorem 22.4.

**Delivers.** Asymptotic normality $\sqrt{n}(\widehat{\theta} - \theta _ 0) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ with $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1}$ under local $L^2$ continuity in expectation.

**Statement.**
**Theorem 22.5** The results of Theorem 22.4 hold if Assumption 4 is replaced with the following condition: For all ${\delta\gt0}$ and all $\theta _ {1} \in 𝒩$,

$$
    \left(𝔼\left[\sup _ {\left\Vert\theta-\theta _ {1}\right\Vert\lt\delta}\left\Vert\psi(Y, X, \theta)-\psi\left(Y, X, \theta _ {1}\right)\right\Vert^{2}\right]\right)^{1 / 2} \leq C \delta^{\psi} \qquad (22.4)
$$

for some $C\lt\infty$ and ${0\lt\psi\lt\infty}$.

**Proof.** Not proved in source. The book says: "See Theorem 18.5 of Probability and Statistics for Economists or Theorem 5 of Andrews (1994)."

**Note (printed slip).** Display (22.4) and the line following it reuse the symbol $\psi$ both for the vector-valued score function $\psi(Y, X, \theta)$ on the left-hand side and for the positive scalar exponent ${0 \lt \psi \lt \infty}$ in $C\delta^\psi$ on the right-hand side.

**Note (addendum).** Mathematical completion (omitted proof via $L^{2}$-bracketing): Retain the hypotheses of `Theorem 22.4` (with i.i.d. $(Y _ {i}, X _ {i})$, $\psi(\theta) = 𝔼[\psi(Y, X, \theta)]$ on $𝒩$, and approximate sample FOC $\sqrt{n}\bar{\psi} _ {n}(\widehat{\theta}) = o _ {p}(1)$ to accommodate discontinuous scores where $\bar{\psi} _ {n}(\widehat{\theta})$ need not equal ${0}$ identically), and write $\alpha \in (0, \infty)$ for the scalar Hölder exponent printed as $\psi$ on the right-hand side of (22.4) (assuming measurable local suprema, or outer expectation). On any compact ball $\overline{B}(\theta _ {0}, \delta) \subset 𝒩$ ($0 \lt \delta \le \delta _ {0}$), covering $\overline{B}(\theta _ {0}, \delta) \subset ℝ^{k}$ by $M(r) \le (1 + 2\delta/r)^{k}$ Euclidean balls $B(\theta _ {m}, r)$ of radius $r = (\varepsilon/(2C))^{1/\alpha}$ and pairing each $\theta \in B(\theta _ {m}, r)$ with bracket $[\psi(\cdot, \theta _ {m}) - \Delta _ {r}(\cdot, \theta _ {m}),\thinspace \psi(\cdot, \theta _ {m}) + \Delta _ {r}(\cdot, \theta _ {m})]$ (where $\Delta _ {r}(Y, X, \theta _ {m}) := \sup _ {\Vert\theta - \theta _ {m}\Vert \lt r}\Vert\psi(Y, X, \theta) - \psi(Y, X, \theta _ {m})\Vert$ satisfies $(𝔼[\Delta _ {r}^{2}])^{1/2} \le Cr^{\alpha} = \varepsilon/2$ by (22.4)) bounds the $L^{2}(P)$-bracketing number of $ℱ _ {\delta} := \lbrace\psi(\cdot, \theta) - \psi(\cdot, \theta _ {0}) : \Vert\theta - \theta _ {0}\Vert \le \delta\rbrace$ by $\log N _ {[\thinspace]}(\varepsilon, ℱ _ {\delta}, L^{2}(P)) \lesssim k\alpha^{-1}\log(C\delta^{\alpha}/\varepsilon)$ for $0 \lt \varepsilon \le C\delta^{\alpha}$, whose bracketing entropy integral $\int _ {0}^{C\delta^{\alpha}}\sqrt{\log N _ {[\thinspace]}(\varepsilon, ℱ _ {\delta}, L^{2}(P))}\thinspace d\varepsilon \lesssim \delta^{\alpha} \to 0$ as ${\delta \downarrow 0}$. By `hansen_2022_probabilitystatistics :: Theorem 18.5` (Andrews (1994, Theorem 5)), $v _ {n}(\theta) = \sqrt{n}(\bar{\psi} _ {n}(\theta) - \psi(\theta))$ satisfies stochastic equicontinuity (22.6), and the remainder of the proof of `Theorem 22.4` yields $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$.

**Note.** Section 22.7 Asymptotic Distribution Under Broader Conditions. Source passage: Ch_22/Ch_22.md, lines 230-236; manuscript p. 767.

**Note (references).** (1) Andrews, Donald W.K. (1994): “Empirical process methods in econometrics”, in *Handbook of Econometrics*, *Volume 4*, ch 37. Robert F. Engle and Daniel L. McFadden (editors), 2247-2294. Elsevier. · [DOI 10.1016/S1573-4412(05)80006-6](https://doi.org/10.1016/S1573-4412%2805%2980006-6) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch22/MEstimators.lean#L543-L610)
