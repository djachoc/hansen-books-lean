[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.8

**Depends on:** Definition (11.13 quantile interval), Definition 11.3, Definition (11.12 empirical distribution function), Definition (11.13 empirical quantile interval), Theorem 7.4

**Regime.** i.i.d. univariate observations, interior level and estimator between the adjacent order-statistic bounds.

**Delivers.** Convergence in probability to the population quantile interval.

**Statement.**
**Theorem 11.8** Let $\widehat{q}(\alpha)$ be any estimator satisfying $X _ {(j-1)} \leq \widehat{q}(\alpha) \leq X _ {(j+1)}$ where $j=\lceil n \alpha\rceil$. If $X _ {i}$ are i.i.d. and ${0\lt\alpha\lt1}$, then $\widehat{q}(\alpha) \xrightarrow[p]{ }\left[q(\alpha), q^{+}(\alpha)\right]$ as $n \rightarrow \infty$.

**Proof.**
Fix ${\epsilon\gt0}$. Set $\delta _ {1}=F(q(\alpha))-F(q(\alpha)-\epsilon)$. Note that $\delta _ {1}\gt0$ by the definition of $q(\alpha)$ and the assumption $\alpha=F(q(\alpha))\gt0$. The WLLN (Theorem 7.4) implies that

$$
    F _ {n}(q(\alpha)-\epsilon)-F(q(\alpha)-\epsilon)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq q(\alpha)-\epsilon\right\rbrace-𝔼[\mathbb{1}\lbrace X \leq q(\alpha)-\epsilon\rbrace] \underset{p}{\longrightarrow} 0
$$

which means that there is a $\bar{n} _ {1}\lt\infty$ such that for all $n \geq \bar{n} _ {1}$

$$
    ℙ\left(\left\vert F(q(\alpha)-\epsilon)-F _ {n}(q(\alpha)-\epsilon)\right\vert\gt\delta _ {1} / 2\right) \leq \epsilon .
$$

Assume as well that $\bar{n} _ {1}\gt2 / \delta _ {1}$. The inequality $\widehat{q}(\alpha) \geq X _ {(j-1)}$ means that $\widehat{q}(\alpha)\lt q(\alpha)-\epsilon$ implies

$$
    F _ {n}(q(\alpha)-\epsilon) \geq(j-1) / n \geq \alpha-1 / n .
$$

Thus for all $n \geq \bar{n} _ {1}$

$$
    \begin{aligned}
    ℙ\left[\widehat{q}(\alpha)\lt q _ {\alpha}-\epsilon\right] & \leq ℙ\left[F _ {n}(q(\alpha)-\epsilon) \geq \alpha-1 / n\right] \cr
    & =ℙ\left[F _ {n}(q(\alpha)-\epsilon)-F(q(\alpha)-\epsilon) \geq \delta _ {1}-1 / n\right] \cr
    & \leq ℙ\left[\left\vert F _ {n}(q(\alpha)-\epsilon)-F(q(\alpha)-\epsilon)\right\vert\gt\delta _ {1} / 2\right] \leq \epsilon .
    \end{aligned}
$$

Now set $\delta _ {2}=F^{+}\left(q^{+}(\alpha)+\epsilon\right)-F^{+}\left(q^{+}(\alpha)\right)$. Note that $\delta _ {2}\gt0$ by the definition of $q^{+}(\alpha)$ and the assumption $\alpha=F^{+}\left(q^{+}(\alpha)\right)\lt1$. The WLLN implies that

$$
    F _ {n}^{+}(q(\alpha)+\epsilon)-F^{+}(q(\alpha)+\epsilon)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i}\lt q(\alpha)+\epsilon\right\rbrace-𝔼[\mathbb{1}\lbrace X\lt q(\alpha)+\epsilon\rbrace] \underset{p}{\longrightarrow} 0
$$

which means that there is a $\bar{n} _ {2}\lt\infty$ such that for all $n \geq \bar{n} _ {2}$

$$
    ℙ\left[\left\vert F _ {n}^{+}(q(\alpha)+\epsilon)-F^{+}(q(\alpha)+\epsilon)\right\vert\gt\delta _ {2} / 2\right] \leq \epsilon .
$$

Again assume that $\bar{n} _ {2}\gt2 / \delta _ {2}$. The inequality $\widehat{q}(\alpha) \leq X _ {(j+1)}$ means that $\widehat{q}(\alpha)\gt q^{+}(\alpha)+\epsilon$ implies

$$
    F _ {n}^{+}\left(q^{+}(\alpha)+\epsilon\right) \leq j / n \leq \alpha+1 / n .
$$

Thus for all $n \geq \bar{n} _ {2}$

$$
    \begin{aligned}
    ℙ\left[\widehat{q}(\alpha)\gt q^{+}(\alpha)+\epsilon\right] & \leq ℙ\left[F _ {n}^{+}\left(q^{+}(\alpha)+\epsilon\right) \leq \alpha+1 / n\right] \cr
    & \leq ℙ\left[F^{+}\left(q^{+}(\alpha)+\epsilon\right)-F _ {n}^{+}\left(q^{+}(\alpha)+\epsilon\right)\gt\delta _ {2} / 2\right] \cr
    & \leq ℙ\left[\left\vert F _ {n}^{+}(q(\alpha)+\epsilon)-F^{+}(q(\alpha)+\epsilon)\right\vert\gt\delta _ {2} / 2\right] \leq \epsilon .
    \end{aligned}
$$

We have shown that for all $n \geq \max \left[\bar{n} _ {1}, \bar{n} _ {2}\right]$

$$
    ℙ\left[q(\alpha)-\epsilon \leq \widehat{q}(\alpha) \leq q^{+}(\alpha)+\epsilon\right] \geq 1-2 \epsilon
$$

which establishes the result.

**Note (printed slip).** In the upper-tail half of the proof, the WLLN display, the probability bound defining n̄₂, and the final line of the upper-tail inequality chain print q(α) + ε inside Fₙ⁺(·) and F⁺(·); read q⁺(α) + ε throughout, matching δ₂ = F⁺(q⁺(α) + ε) − F⁺(q⁺(α)).

**Note (addendum).** The proof uses α = F(q(α)) and later α = F⁺(q⁺(α)), while the statement allows discrete distributions. An atom can straddle α, in which case the endpoint inequalities defining the quantile interval still hold but the equalities used in the argument can fail.

**Note (addendum).** Mathematical completion (valid proof of Theorem 11.8 for arbitrary distributions): First, for $X _ {(j-1)}$ and $X _ {(j+1)}$ ($j = \lceil n\alpha \rceil$, $\alpha \in (0, 1){}$) to be well-defined order statistics in $\lbrace1, \dots, n\rbrace$, assume $n \gt \max(1/\alpha, 1/(1 - \alpha))$ so $2 \le j \le n - 1$ (or set $X _ {(0)} := -\infty$, $X _ {(n+1)} := +\infty$ for smaller $n$). Second, when a discrete atom straddles $\alpha$, the printed proof's gap constants $\delta _ {1} = F(q(\alpha)) - F(q(\alpha) - \epsilon)$ and $\delta _ {2} = F^{+}(q^{+}(\alpha) + \epsilon) - F^{+}(q^{+}(\alpha))$ make the displayed probability inequalities *strictly false*: for $ℙ[X = 0] = 0.9, ℙ[X = 1] = 0.1$, $\alpha = 0.8$, and $\epsilon = 0.5$, we have $q^{+}(0.8) = 0$ with $F^{+}(0) = 0 \lt 0.8$ and $F^{+}(0.5) = 0.9$, giving $\delta _ {2} = 0.9$ ($\delta _ {2}/2 = 0.45$), so for $n = 10 \gt 2/\delta _ {2}$ we get $ℙ[F _ {n}^{+}(0.5) \le 0.8 + 1/10] \approx 0.6513 \not\le 0.00015 \approx ℙ[F^{+}(0.5) - F _ {n}^{+}(0.5) \gt 0.45]$! *Complete valid proof*: Fix ${\epsilon \gt 0}$ and define instead $\tilde{\delta} _ {1} := \alpha - F(q(\alpha) - \epsilon)$ and $\tilde{\delta} _ {2} := F^{+}(q^{+}(\alpha) + \epsilon) - \alpha$. Because $q(\alpha) - \epsilon \lt q(\alpha) = \inf\lbrace x : F(x) \ge \alpha\rbrace$ and $q^{+}(\alpha) + \epsilon \gt q^{+}(\alpha) = \sup\lbrace x : F^{+}(x) \le \alpha\rbrace$, we strictly have $\tilde{\delta} _ {1} \gt 0$ and $\tilde{\delta} _ {2} \gt 0$ for *every* distribution $F$. On $\lbrace\widehat{q}(\alpha) \lt q(\alpha) - \epsilon\rbrace$, $X _ {(j-1)} \le \widehat{q}(\alpha) \lt q(\alpha) - \epsilon$ implies at least $j - 1$ sample values are $\le q(\alpha) - \epsilon$, so $F _ {n}(q(\alpha) - \epsilon) \ge (j - 1)/n \ge \alpha - 1/n$ and hence $F _ {n}(q(\alpha) - \epsilon) - F(q(\alpha) - \epsilon) \ge \tilde{\delta} _ {1} - 1/n \gt \tilde{\delta} _ {1}/2$ for all $n \gt 2/\tilde{\delta} _ {1}$; by Theorem 7.4, $ℙ[\widehat{q}(\alpha) \lt q(\alpha) - \epsilon] \to 0$. Symmetrically, on $\lbrace\widehat{q}(\alpha) \gt q^{+}(\alpha) + \epsilon\rbrace$, $X _ {(j+1)} \ge \widehat{q}(\alpha) \gt q^{+}(\alpha) + \epsilon$ implies all $n - j$ sample values $X _ {(j+1)}, \dots, X _ {(n)}$ exceed $q^{+}(\alpha) + \epsilon$, leaving at most $j$ values $\lt q^{+}(\alpha) + \epsilon$, so $F _ {n}^{+}(q^{+}(\alpha) + \epsilon) \le j/n \lt \alpha + 1/n$ and hence $F^{+}(q^{+}(\alpha) + \epsilon) - F _ {n}^{+}(q^{+}(\alpha) + \epsilon) \gt \tilde{\delta} _ {2} - 1/n \gt \tilde{\delta} _ {2}/2$ for all $n \gt 2/\tilde{\delta} _ {2}$; by Theorem 7.4 applied to $\mathbb{1}\lbrace X _ {i} \lt q^{+}(\alpha) + \epsilon\rbrace$, $ℙ[\widehat{q}(\alpha) \gt q^{+}(\alpha) + \epsilon] \to 0$. By Boole's union bound (Theorem 1.2), $ℙ[q(\alpha) - \epsilon \le \widehat{q}(\alpha) \le q^{+}(\alpha) + \epsilon] \to 1$ (and Theorem 7.12 strengthens this to $\mathop{\mathrm{dist}}\nolimits(\widehat{q}(\alpha), [q(\alpha), q^{+}(\alpha)]) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 986-986; proof lines 1020-1082; manuscript p. 244.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L201-L419)
