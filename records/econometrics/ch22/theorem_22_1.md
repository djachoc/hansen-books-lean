[Econometrics: records](../README.md) / [`ch22`](README.md)

### Theorem 22.1

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.3 population criterion and identification), Definition 22.1

**Regime.** General sample criterion $S _ n(\theta)$ and population criterion $S(\theta)$ on parameter space $\Theta$; uniform convergence in probability of $S _ n$ to $S$ over $\Theta$ and well-separated unique minimizer $\theta _ 0$; no explicit i.i.d. or moment condition.

**Delivers.** Consistency $\widehat{\theta} \xrightarrow{p} \theta _ 0$ of the m-estimator.

**Statement.**
**Theorem 22.1** $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as $n \rightarrow \infty$ if

1. $S _ {n}(\theta)$ converges in probability to $S(\theta)$ uniformly over $\theta \in \Theta$.
2. $\theta _ {0}$ uniquely minimizes $S(\theta)$ in the sense that for all ${\epsilon\gt0}$,

$$
    \inf _ {\theta:\left\Vert\theta-\theta _ {0}\right\Vert \geq \epsilon} S(\theta)\gt S\left(\theta _ {0}\right) .
$$

**Proof.**
The proof proceeds in two steps. First, we show that $S(\widehat{\theta}) \xrightarrow[p]{ } S(\theta)$. Second we show that this implies $\widehat{\theta} \xrightarrow[p]{ } \theta$.

Since $\theta _ {0}$ minimizes $S(\theta), S\left(\theta _ {0}\right) \leq S(\widehat{\theta})$. Hence

$$
    \begin{aligned}
    0 & \leq S(\widehat{\theta})-S\left(\theta _ {0}\right) \cr
    & =S(\widehat{\theta})-S _ {n}(\widehat{\theta})+S _ {n}\left(\theta _ {0}\right)-S\left(\theta _ {0}\right)+S _ {n}(\widehat{\theta})-S _ {n}\left(\theta _ {0}\right) \cr
    & \leq 2 \sup _ {\theta \in \Theta}\left\Vert S _ {n}(\theta)-S(\theta)\right\Vert \xrightarrow[p]{ } 0 .
    \end{aligned}
$$

The second inequality uses the fact that $\widehat{\theta}$ minimizes $S _ {n}(\theta)$ so $S _ {n}(\widehat{\theta}) \leq S _ {n}\left(\theta _ {0}\right)$ and replaces the other two pairwise comparisons by the supremum. The final convergence is the assumed uniform convergence in probability.

*[Figure 22.2: image not reproduced; see manuscript p. 769.]*

Figure 22.2: Consistency of M-Estimator

The preceeding argument is illustrated in Figure 22.2. The figure displays the expected criterion $S(\theta)$ with the solid line, and the sample criterion $S _ {n}(\theta)$ is displayed with the dashed line. The distances between the two functions at the true value $\theta _ {0}$ and the estimator $\widehat{\theta}$ are marked by the two dash-dotted lines. The sum of these two lengths is greater than the vertical distance between $S(\widehat{\theta})$ and $S\left(\theta _ {0}\right)$ because the latter distance equals the sum of the two dash-dotted lines plus the vertical height of the thick section of the dashed line (between $S _ {n}\left(\theta _ {0}\right)$ and $S _ {n}(\widehat{\theta})$ ) which is positive because $S _ {n}(\widehat{\theta}) \leq S _ {n}\left(\theta _ {0}\right)$. The lengths of the dotted lines converge to zero under the assumption of uniform convergence. Hence $S(\widehat{\theta})$ converges to $S\left(\theta _ {0}\right)$. This completes the first step.

In the second step of the proof we show $\widehat{\theta} \xrightarrow[p]{ } \theta$. Fix ${\epsilon\gt0}$. The unique minimum assumption implies there is a ${\delta\gt0}$ such that $\left\Vert\theta _ {0}-\theta\right\Vert\gt\epsilon$ implies $S(\theta)-S\left(\theta _ {0}\right) \geq \delta$. This means that $\left\Vert\theta _ {0}-\widehat{\theta}\right\Vert\gt\epsilon$ implies $S(\widehat{\theta})-S\left(\theta _ {0}\right) \geq \delta$. Hence

$$
    ℙ\left[\left\Vert\theta _ {0}-\widehat{\theta}\right\Vert\gt\epsilon\right] \leq ℙ\left[S(\widehat{\theta})-S\left(\theta _ {0}\right) \geq \delta\right] .
$$

The right-hand-side converges to zero because $S(\widehat{\theta}) \xrightarrow[p]{ } S(\theta)$. Thus the left-hand-side converges to zero as well. Since $\epsilon$ is arbitrary this implies that $\widehat{\theta} \xrightarrow[p]{ } \theta$ as stated.

To illustrate, again examine Figure 22.2. We see $S(\widehat{\theta})$ marked on the graph of $S(\theta)$. Since $S(\widehat{\theta})$ converges to $S\left(\theta _ {0}\right)$ this means that $S(\widehat{\theta})$ slides down the graph of $S(\theta)$ towards the minimum. The only way for $\widehat{\theta}$ to not converge to $\theta _ {0}$ would be if the function $S(\theta)$ were flat at the minimum. This is excluded by the assumption of a unique minimum.

**Note (printed slip).** In the proof, the target parameter is printed without its subscript ${0}$ five times: $S(\widehat{\theta}) \xrightarrow[p]{} S(\theta)$ and $\widehat{\theta} \xrightarrow[p]{} \theta$ in the opening two-step summary, and again $\widehat{\theta} \xrightarrow[p]{} \theta$, $S(\widehat{\theta}) \xrightarrow[p]{} S(\theta)$, and $\widehat{\theta} \xrightarrow[p]{} \theta$ in the second step. Read $S(\theta _ 0)$ and $\theta _ 0$ throughout.

**Note (addendum).** Mathematical completion: Implicitly assumes $\widehat{\theta}$ is a measurable $\Theta$-valued sequence satisfying $S _ {n}(\widehat{\theta}) \le S _ {n}(\theta _ {0}) + o _ {p}(1)$ (with $\theta _ {0} \in \Theta$ and $\vert S(\theta _ {0})\vert \lt \infty$; in the first display of the proof, the norm $\Vert S _ {n}(\theta) - S(\theta)\Vert$ on scalar criteria denotes $\vert S _ {n}(\theta) - S(\theta)\vert$). In Condition 2, the infimum runs over $\Theta _ {\epsilon} := \lbrace\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \epsilon\rbrace$: if $\Theta _ {\epsilon} = \emptyset$ (for bounded $\Theta$ and large $\epsilon$), $\inf \emptyset = +\infty \gt S(\theta _ {0})$ holds vacuously and $ℙ[\Vert\widehat{\theta} - \theta _ {0}\Vert \gt \epsilon] = 0$; if $\Theta _ {\epsilon} \ne \emptyset$, setting $\delta := \inf _ {\theta \in \Theta _ {\epsilon}} S(\theta) - S(\theta _ {0}) \gt 0$ implies $\lbrace\Vert\widehat{\theta} - \theta _ {0}\Vert \gt \epsilon\rbrace \subset \lbrace\widehat{\theta} \in \Theta _ {\epsilon}\rbrace \subset \lbrace S(\widehat{\theta}) - S(\theta _ {0}) \ge \delta\rbrace$ (when $\delta = +\infty$, $S(\theta) = +\infty$ on $\Theta _ {\epsilon}$ cannot occur under finite $S$). Note that well-separated uniqueness (Condition 2) is strictly stronger than pointwise uniqueness $S(\theta) \gt S(\theta _ {0})$ ($\theta \ne \theta _ {0}$) when $\Theta$ is non-compact: on $\Theta = ℝ$, $S(\theta) = \theta^{2}/(1 + \theta^{4})$ has unique global minimizer $\theta _ {0} = 0$, yet $\lim _ {\vert\theta\vert \to \infty} S(\theta) = 0 = S(0)$ violates Condition 2 and admits inconsistent sample minimizers diverging to $\infty$.

**Note.** Condition 2 (well-separated uniqueness) excludes sequences $\theta _ j \in \Theta$ not converging to $\theta _ 0$ along which $S(\theta _ j) \to S(\theta _ 0)$. Section 22.4 Consistency. Source passage: Ch_22/Ch_22.md, lines 103-109; proof lines 299-327; manuscript p. 764.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch22/MEstimators.lean#L29-L61)
