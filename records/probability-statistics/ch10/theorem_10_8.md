[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.8

**Depends on:** Definition 10.4, Definition (10.4 expected log density), Definition (10.4 average log likelihood), Theorem 18.2

**Regime.** i.i.d. sample, stated integrability bound, almost sure continuity, compact parameter space and unique population maximizer.

**Delivers.** Consistency of the MLE in probability.

**Statement.**
**Theorem 10.8** Assume

1. $X _ {i}$ are i.i.d.
2. $𝔼\vert\log f(X \mid \theta)\vert \leq G(X)$ and $𝔼[G(X)]\lt\infty$.
3. $\log f(X \mid \theta)$ is continuous in $\theta$ with probability one.
4. $\Theta$ is compact.
5. For all $\theta \neq \theta _ {0}, \ell(\theta)\lt\ell\left(\theta _ {0}\right)$.

Then $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as $n \rightarrow \infty$.

**Proof.**
The proof proceeds in three steps. First, we show that $\bar{\ell} _ {n}(\theta) \xrightarrow[p]{ } \ell(\theta)$ uniformly in $\theta$. Second, we show that $\ell(\widehat{\theta}) \xrightarrow[p]{ } \ell(\theta)$. Third, we show that this implies $\widehat{\theta} \xrightarrow[p]{ } \theta$.

We appeal to Theorem 18.2 of Chapter 18 setting $g(x, \theta)=\log f(x \mid \theta)$ whose assumptions (part (c)) are satisfied by those stated for Theorem 10.8. Theorem 18.2 implies

$$
    \sup _ {\theta \in \Theta}\left\Vert\bar{\ell} _ {n}(\theta)-\ell(\theta)\right\Vert \underset{p}{\longrightarrow} 0 . \qquad (10.6)
$$

That is the first step.

Since $\theta _ {0}$ maximizes $\ell(\theta), \ell\left(\theta _ {0}\right) \geq \ell(\widehat{\theta})$. Hence

$$
    \begin{aligned}
    0 & \leq \ell\left(\theta _ {0}\right)-\ell(\widehat{\theta}) \cr
    & =\ell\left(\theta _ {0}\right)-\bar{\ell} _ {n}\left(\theta _ {0}\right)+\bar{\ell} _ {n}(\widehat{\theta})-\ell(\widehat{\theta})+\bar{\ell} _ {n}\left(\theta _ {0}\right)-\bar{\ell} _ {n}(\widehat{\theta}) \cr
    & \leq \ell\left(\theta _ {0}\right)-\bar{\ell} _ {n}\left(\theta _ {0}\right)+\bar{\ell} _ {n}(\widehat{\theta})-\ell(\widehat{\theta}) \cr
    & \leq 2 \sup _ {\theta \in \Theta}\left\Vert\bar{\ell} _ {n}(\theta)-\ell(\theta)\right\Vert \cr
    & \underset{p}{\longrightarrow} 0 .
    \end{aligned}
$$

The second inequality uses the fact that $\widehat{\theta}$ maximizes $\bar{\ell} _ {n}(\theta)$ so $\bar{\ell} _ {n}\left(\theta _ {0}\right)-\bar{\ell} _ {n}(\widehat{\theta}) \leq 0$. The third inequality replaces the two pairwise comparisons by the supremum. The final convergence is (10.6). This is the second step.

The preceeding argument is illustrated in Figure 10.7. The figure displays the expected log density $\ell(\theta)$ and the average log-likelihood $\bar{\ell} _ {n}(\theta)$. The distances between the two functions at the true value $\theta _ {0}$ and the MLE $\widehat{\theta}$ are marked by the two dashed lines. The sum of these two lengths is greater than the vertical distance between $\ell\left(\theta _ {0}\right)$ and $\ell(\widehat{\theta})$, because the latter distance equals the sum of the two dashed lines plus the vertical height of the thick section of $\bar{\ell} _ {n}(\theta)$ (between $\theta _ {0}$ and $\widehat{\theta}$ ) which is positive since $\bar{\ell} _ {n}(\widehat{\theta}) \geq \bar{\ell} _ {n}\left(\theta _ {0}\right)$. The sum of these components converge to zero under (10.6). Hence $\ell(\widehat{\theta})$ converges to $\ell\left(\theta _ {0}\right)$.

In the third step of the proof we show $\widehat{\theta} \xrightarrow[p]{ } \theta$. Pick ${\epsilon\gt0}$. The fifth assumption implies that there is a ${\delta\gt0}$ such that $\left\Vert\theta _ {0}-\theta\right\Vert\gt\epsilon$ implies $\ell\left(\theta _ {0}\right)-\ell(\theta) \geq \delta$. This means that $\left\Vert\theta _ {0}-\widehat{\theta}\right\Vert\gt\epsilon$ implies $\ell\left(\theta _ {0}\right)-\ell(\widehat{\theta}) \geq \delta$. Hence

$$
    ℙ\left[\left\Vert\theta _ {0}-\widehat{\theta}\right\Vert\gt\epsilon\right] \leq ℙ\left[\ell\left(\theta _ {0}\right)-\ell(\widehat{\theta}) \geq \delta\right] .
$$

The right-hand-side converges to zero since $\ell(\widehat{\theta}) \xrightarrow[p]{ } \ell(\theta)$. Thus the left-hand-side converges to zero as well. Since $\epsilon$ is arbitrary this implies that $\widehat{\theta} \xrightarrow[p]{ } \theta$ as stated.

To illustrate, again examine Figure 10.7. We see $\ell(\widehat{\theta})$ marked on the graph of $\ell(\theta)$. Since $\ell(\widehat{\theta})$ converges to $\ell\left(\theta _ {0}\right)$ this means that $\ell(\widehat{\theta})$ slides up the graph of $\ell(\theta)$ towards the maximum. The only way for $\widehat{\theta}$ to not converge to $\theta _ {0}$ would be if the function $\ell(\theta)$ were flat at the maximum, and this is excluded by the assumption of a unique maximum.

**Note (printed slip).** Assumption 2 prints E&#124;log f(X ∣ θ)&#124; ≤ G(X); read &#124;log f(X ∣ θ)&#124; ≤ G(X), a pointwise integrable envelope.

**Note (printed slip).** In the proof's opening outline and third step, ℓ(θ̂) →p ℓ(θ) and θ̂ →p θ omit the subscript 0 on the limit; read ℓ(θ₀) and θ₀.

**Note (printed slip).** In the Figure 10.7 discussion, 'the sum of the two dashed lines plus the vertical height of the thick section' should read 'minus the vertical height of the thick section', matching the preceding decomposition.

**Note (addendum).** Mathematical completion: Assume $\theta _ {0} \in \Theta \subseteq ℝ^{m}$, $(x, \theta) \mapsto \log f(x \mid \theta)$ is measurable in $x$ for each $\theta \in \Theta$, and (correcting assumption 2) $\sup _ {\theta \in \Theta}\vert\log f(X \mid \theta)\vert \le G(X)$ with measurable $G \in L^{1}$ (Newey and McFadden (1994, Lemma 2.4), Newey and McFadden (1994, Theorem 2.5)). Together with assumptions 3 and 4, Jennrich (1969, Lemma 2) ensures $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\bar{\ell} _ {n}(\theta)$ is a.s. non-empty and admits a measurable selector $\widehat{\theta}$, though Step 2 holds for any approximate maximizer satisfying $\bar{\ell} _ {n}(\widehat{\theta}) \ge \bar{\ell} _ {n}(\theta _ {0}) - o _ {p}(1)$ (van der Vaart (1998, Theorem 5.7)); also read absolute-value bars $\vert\bar{\ell} _ {n}(\theta) - \ell(\theta)\vert$ for the norm bars on the scalar $\bar{\ell} _ {n} - \ell$. In Step 3 of the proof, assumption 5 ($\ell(\theta) \lt \ell(\theta _ {0})$ for $\theta \ne \theta _ {0}$) does *not* by itself imply the existence of a well-separation gap ${\delta \gt 0}$ (Newey and McFadden (1994, Theorem 2.1), `hansen_2022_econometrics :: Theorem 22.1`); this step uses assumptions 2, 3, 4, and 5 jointly (`hansen_2022_econometrics :: Theorem 22.2`, `hansen_2022_econometrics :: Theorem 22.3`). Specifically, for any sequence $\theta _ {k} \to \theta$ in $\Theta$, $\log f(X \mid \theta _ {k}) \to \log f(X \mid \theta)$ a.s. (assumption 3) and $\vert\log f(X \mid \theta _ {k})\vert \le G(X) \in L^{1}$ (assumption 2), so `Theorem A.26` implies $\ell(\theta _ {k}) \to \ell(\theta)$, proving continuity of $\ell : \Theta \to ℝ$. Given ${\epsilon \gt 0}$, replace the open complement $\lbrace\Vert\theta - \theta _ {0}\Vert \gt \epsilon\rbrace$ by the closed subset $K _ {\epsilon} := \lbrace\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \epsilon\rbrace$, which is compact inside compact $\Theta$ (assumption 4). If $K _ {\epsilon} = \emptyset$, $ℙ(\Vert\widehat{\theta} - \theta _ {0}\Vert \gt \epsilon) = 0$; if $K _ {\epsilon} \ne \emptyset$, continuity of $\ell$ on compact $K _ {\epsilon}$ guarantees by Weierstrass's extreme value theorem (Bass (2024, Proposition 1.2)) a maximizer $\theta^{\ast} \in K _ {\epsilon}$ with $\sup _ {\theta \in K _ {\epsilon}}\ell(\theta) = \ell(\theta^{\ast})$, and since $\Vert\theta^{\ast} - \theta _ {0}\Vert \ge \epsilon \gt 0$ implies $\theta^{\ast} \ne \theta _ {0}$, assumption 5 yields $\delta := \ell(\theta _ {0}) - \ell(\theta^{\ast}) \gt 0$ such that $\Vert\theta - \theta _ {0}\Vert \gt \epsilon \implies \theta \in K _ {\epsilon} \implies \ell(\theta _ {0}) - \ell(\theta) \ge \delta$. Under correct specification (`Definition 10.2`), assumption 5 holds automatically by `Theorem 10.2`. Note finally two classic relaxations: when $\Theta$ is convex (possibly unbounded) and $\theta \mapsto \log f(X \mid \theta)$ is concave, pointwise WLLN (`Theorem 7.4`) plus unique maximization at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ yields $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ *without* compactness or uniform envelopes (Newey and McFadden (1994, Theorem 2.7), used in `hansen_2022_econometrics :: Theorem 25.2`); and Wald's one-sided upper-semicontinuity condition $𝔼[\sup _ {\theta \in B}\log(f(X \mid \theta)/f(X \mid \theta _ {0}))] \lt \infty$ avoids two-sided $L^{1}$ domination (van der Vaart (1998, Theorem 5.14)).

**Note.** Section 10.12 Consistent Estimation. Source passage: Ch_10/Ch_10.md, lines 769-777; proof lines 1314-1348; manuscript p. 209.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L541-L570). Also: [`theorem_10_8_of_nonneg`](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L517-L539), [`theorem_10_8`](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L438-L462)
