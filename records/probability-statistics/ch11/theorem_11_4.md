[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.4

**Depends on:** Theorem 11.3, Definition (11.9 moment equation estimator), Definition (11.10 moment matrices)

**Regime.** i.i.d., finite second moment, continuous expected derivative, locally Lipschitz moments, full rank Q and an interior parameter, inherited: Theorem 11.3.

**Delivers.** Asymptotic normality of the moment estimator with inverse-Jacobian sandwich covariance.

**Statement.**
**Theorem 11.4** Assume the conditions of Theorem 11.3 hold, plus

1. $𝔼\left[\left\Vert m\left(X, \beta _ {0}\right)\right\Vert^{2}\right]\lt\infty$.
2. $\frac{\partial}{\partial \beta} 𝔼[m(x, \beta)]$ is continuous in $\beta \in 𝒩$.
3. $m(X, \beta)$ is Lipschitz-continuous in $𝒩$.
4. $𝑸$ is full rank.
5. $\beta _ {0}$ is in the interior of $B$.

Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\beta}-\beta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑽)
$$

where $𝑽=𝑸^{-1 \prime} \Omega 𝑸^{-1}$.

**Proof.** Not proved in source.

**Note (printed slip).** Assumption 2 prints ∂/∂β 𝔼[m(x, β)] with lowercase x; read ∂/∂β 𝔼[m(X, β)], with the expectation taken over the random variable X.

**Note (addendum).** Mathematical completion (omitted proof of asymptotic normality for nonlinear moment equations): Make Assumption 3 precise as stochastic Lipschitz continuity on a convex open ball $𝒩 = B(\beta _ {0}, r _ {0}) \subseteq \mathop{\mathrm{int}}\nolimits(B)$ around $\beta _ {0}$ (Assumption 5): $\Vert m(x, \beta _ {1}) - m(x, \beta _ {2})\Vert \le L(x)\Vert\beta _ {1} - \beta _ {2}\Vert$ for all $\beta _ {1}, \beta _ {2} \in 𝒩$ with Borel-measurable $L$ satisfying $𝔼[L(X)^{2}] \lt \infty$, and let $𝑸(\beta) := \frac{\partial}{\partial \beta}m _ {0}(\beta)^{\prime} \in ℝ^{k \times k}$ ($m _ {0}(\beta) := 𝔼[m(X, \beta)]$) be continuous on $𝒩$ (Assumption 2) with $𝑸 := 𝑸(\beta _ {0})$ nonsingular ($\det 𝑸 \ne 0$, Assumption 4). (1) *Existence of an exact root w.p.a. 1*: Choose $r \in (0, r _ {0})$ so $\Vert(𝑸^{\prime})^{-1}\Vert\sup _ {\beta \in \overline{B}(\beta _ {0}, r)}\Vert 𝑸(\beta)^{\prime} - 𝑸^{\prime}\Vert \le 1/2$, and set $T _ {n}(\beta) := \beta - (𝑸^{\prime})^{-1}\bar{m} _ {n}(\beta)$ on $\overline{B}(\beta _ {0}, r)$. Since $m _ {0}(\beta) = (\int _ {0}^{1}𝑸(\beta _ {0} + t(\beta - \beta _ {0}))^{\prime}\thinspace dt)(\beta - \beta _ {0})$, for all $\beta \in \overline{B}(\beta _ {0}, r)$ we have $\Vert T _ {n}(\beta) - \beta _ {0}\Vert \le \frac{r}{2} + \Vert(𝑸^{\prime})^{-1}\Vert\sup _ {\tilde{\beta} \in B}\Vert\bar{m} _ {n}(\tilde{\beta}) - m _ {0}(\tilde{\beta})\Vert$; by `Theorem 18.2` (case (c), whose conditions are Assumptions 1-4 of `Theorem 11.3`), the second term is $\le r/2$ w.p.a. 1, so Brouwer's fixed-point theorem yields $\widehat{\beta} \in \overline{B}(\beta _ {0}, r)$ solving $\bar{m} _ {n}(\widehat{\beta}) = 0$ w.p.a. 1 (more generally assume $\sqrt{n}\thinspace\bar{m} _ {n}(\widehat{\beta}) = o _ {p}(1){}$). (2) *General* $L^{2}$*-Lipschitz proof* (van der Vaart (1998, Theorem 5.21); `hansen_2022_econometrics :: Theorem 22.4`): By Theorem 11.3, $\widehat{\beta} \xrightarrow{p} \beta _ {0}$, so $ℙ[\widehat{\beta} \in 𝒩] \to 1$. Set $\nu _ {n}(\beta) := \sqrt{n}(\bar{m} _ {n}(\beta) - m _ {0}(\beta))$. Under Assumption 1, Theorem 8.5 gives $\nu _ {n}(\beta _ {0}) = \frac{1}{\sqrt{n}}\sum _ {i=1}^{n}m(X _ {i}, \beta _ {0}) \xrightarrow{d} \mathrm{N}(0, \Omega)$. Because $(𝔼[\sup _ {\Vert\beta - \beta _ {1}\Vert \lt \delta}\Vert m(X, \beta) - m(X, \beta _ {1})\Vert^{2}])^{1/2} \le (𝔼[L(X)^{2}])^{1/2}\delta$ on $𝒩$, Theorem 18.5 and Theorem 18.6 (van der Vaart (1998, Example 19.7)) imply stochastic equicontinuity $\nu _ {n}(\widehat{\beta}) - \nu _ {n}(\beta _ {0}) = o _ {p}(1)$. On $\lbrace\widehat{\beta} \in 𝒩\rbrace$, applying the scalar Mean Value Theorem row-by-row to $m _ {0,j}(\widehat{\beta}) - m _ {0,j}(\beta _ {0}) = \nabla m _ {0,j}(\beta _ {n,j}^{\ast})^{\prime}(\widehat{\beta} - \beta _ {0})$ ($1 \le j \le k$, $\Vert\beta _ {n,j}^{\ast} - \beta _ {0}\Vert \le \Vert\widehat{\beta} - \beta _ {0}\Vert \xrightarrow{p} 0$) stacks to $m _ {0}(\widehat{\beta}) = \widetilde{𝑸} _ {n}^{\prime}(\widehat{\beta} - \beta _ {0})$ with $\widetilde{𝑸} _ {n} \xrightarrow{p} 𝑸$ by Assumption 2 and Theorem 7.7. Substituting into $o _ {p}(1) = \sqrt{n}\thinspace\bar{m} _ {n}(\widehat{\beta}) = \sqrt{n}\thinspace m _ {0}(\widehat{\beta}) + \nu _ {n}(\beta _ {0}) + [\nu _ {n}(\widehat{\beta}) - \nu _ {n}(\beta _ {0})]$ gives $\widetilde{𝑸} _ {n}^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) = -\nu _ {n}(\beta _ {0}) + o _ {p}(1)$; since $\det 𝑸 \ne 0$, $(\widetilde{𝑸} _ {n}^{\prime})^{-1} \xrightarrow{p} 𝑸^{-1\prime}$ w.p.a. 1 by Theorem 7.7, and Theorem 8.7 yields the asymptotically linear expansion $\sqrt{n}(\widehat{\beta} - \beta _ {0}) = -𝑸^{-1\prime}\nu _ {n}(\beta _ {0}) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1\prime}\Omega 𝑸^{-1})$. (3) *Smooth* $C^{1}$ *subcase without empirical processes* (Newey and McFadden (1994, Theorem 3.4); `hansen_2022_econometrics :: Proposition 13.1`): If $m(X, \cdot) \in C^{1}(𝒩)$ a.s. with $𝔼[\sup _ {\beta \in \overline{B}(\beta _ {0}, r)}\Vert\frac{\partial}{\partial \beta}m(X, \beta)^{\prime}\Vert] \lt \infty$, row-wise Mean Value Theorem directly on $\bar{m} _ {n}(\widehat{\beta}) = \bar{m} _ {n}(\beta _ {0}) + \widehat{𝑸} _ {n}^{\ast\prime}(\widehat{\beta} - \beta _ {0})$ and the compact-ball ULLN (`Theorem 18.2`, case (c), applied to $\frac{\partial}{\partial \beta}m(X, \beta)^{\prime}$ on $\overline{B}(\beta _ {0}, r){}$) yield $\widehat{𝑸} _ {n}^{\ast} \xrightarrow{p} 𝑸$ and the same limit under $L^{1}$ rather than $L^{2}$ derivative dominance.

**Note.** Section 11.10 explicitly omits the formal proofs because of their similarity to the maximum-likelihood proofs. Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 757-771; manuscript p. 238-239.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L649-L1021). Also: [`theorem_11_4_expected_jacobian`](../../../lean/Hansen_PSE/Ch11/NonlinearMomentEquations.lean#L597-L647)
