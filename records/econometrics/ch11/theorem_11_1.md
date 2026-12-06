[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.1

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator), Definition (11.5 projection condition and asymptotic score covariance), Exercise 11.4, Assumption 7.2

**Regime.** i.i.d. observations; equation-by-equation projection E[X_j e_j] = 0; finite fourth moments and positive definite regressor second-moment blocks; inherited: Assumption 7.2.

**Delivers.** Joint asymptotic normality sqrt(n)(beta_hat - beta) ->\_d N(0, V_beta) with sandwich covariance V_beta = Q^{-1} Omega Q^{-1}.

**Statement.**
**Theorem 11.1** Under Assumption 7.2, $\sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=$ $𝑸^{-1} \Omega 𝑸^{-1}$ and

$$
    𝑸=𝔼\left[\bar{X}^{\prime} \bar{X}\right]=\left(\begin{array}{cccc}
    𝔼\left[X _ {1} X _ {1}^{\prime}\right] & 0 & \cdots & 0 \cr
    \vdots & \ddots & & \vdots \cr
    0 & 0 & \cdots & 𝔼\left[X _ {m} X _ {m}^{\prime}\right]
    \end{array}\right) .
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.4."

**Note (addendum).** Mathematical completion (multivariate hypotheses and omitted proof): Interpret `Assumption 7.2` for the $m$-equation system (11.1)–(11.2) as: $(Y _ {i}, X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ are i.i.d. Borel-measurable tuples satisfying $\max _ {1 \le j \le m}𝔼[Y _ {ji}^{4}] \lt \infty$, $\max _ {1 \le j \le m}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$, $𝑸 _ {jj} := 𝔼[X _ {ji}X _ {ji}^{\prime}] \gt 0$ for every $j = 1, \dots, m$, and equation-by-equation projection $\beta _ {j} = 𝑸 _ {jj}^{-1}𝔼[X _ {ji}Y _ {ji}]$ so $𝔼[X _ {j i}e _ {j i}] = 0$ (11.9) (moment conditions cannot be dropped altogether, although the limit needs only $𝔼[Y _ {ji}^{2}] \lt \infty$, $𝔼\Vert X _ {ji}\Vert^{2} \lt \infty$ and $𝔼[\Vert X _ {ji}\Vert^{2}e _ {ji}^{2}] \lt \infty$, which already make $\Omega$ finite in step (1) below: for $X _ {1i} \equiv 1$ and heavy-tailed centered Pareto($\alpha$) errors $e _ {1i}$ with $\alpha \in (1, 2)$, $𝔼[e _ {1i}^{2}] = \infty$ and $n^{1-1/\alpha}(\widehat{\beta} _ {1} - \beta _ {1})$ converges to a non-Gaussian $\alpha$-stable law). *Proof*: (1) By `Result (Loève's cr Inequality B.5)` and Cauchy–Schwarz, $𝔼[e _ {ji}^{4}] = 𝔼[(Y _ {ji} - X _ {ji}^{\prime}\beta _ {j})^{4}] \le 8(𝔼[Y _ {ji}^{4}] + \Vert\beta _ {j}\Vert^{4}𝔼\Vert X _ {ji}\Vert^{4}) \lt \infty$ for all $j = 1, \dots, m$. Hence the i.i.d. stacked score vectors $s _ {i} := \bar{X} _ {i}^{\prime}e _ {i} = (X _ {1i}^{\prime}e _ {1i}, \dots, X _ {mi}^{\prime}e _ {mi})^{\prime} \in ℝ^{\bar{k}}$ satisfy $𝔼[s _ {i}] = 0$ by (11.9) and $𝔼\Vert s _ {i}\Vert^{2} = \sum _ {j=1}^{m}𝔼[\Vert X _ {ji}\Vert^{2}e _ {ji}^{2}] \le \sum _ {j=1}^{m}(𝔼\Vert X _ {ji}\Vert^{4})^{1/2}(𝔼[e _ {ji}^{4}])^{1/2} \lt \infty$ by `Result (Cauchy-Schwarz Inequality B.32)`, so $\Omega = 𝔼[s _ {i}s _ {i}^{\prime}] \ge 0$ is finite and `Theorem 6.3` (with `Result (6.4 singular covariance in the CLT)` when $\Omega$ is singular) yields $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}e _ {i} \xrightarrow{d} Z \sim \mathrm{N}(0, \Omega)$. (2) Since $𝔼\Vert\bar{X} _ {i}^{\prime}\bar{X} _ {i}\Vert _ {F} \le \sum _ {j=1}^{m}𝔼\Vert X _ {ji}\Vert^{2} \lt \infty$, `Theorem 6.2` gives $\widehat{𝑸} := \frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} \xrightarrow{p} 𝑸 = \mathop{\mathrm{diag}}\nolimits(𝑸 _ {11}, \dots, 𝑸 _ {mm})$. Because each $𝑸 _ {jj} \gt 0$, $\det(𝑸) = \prod _ {j=1}^{m}\det(𝑸 _ {jj}) \gt 0$ (`Theorem A.1` part 6), so $𝑸 \gt 0$, $ℙ(\det(\widehat{𝑸}) \gt 0) \to 1$, and `Theorem 6.6` gives $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$. (3) On $\lbrace\det(\widehat{𝑸}) \gt 0\rbrace$, `Result (11.3 matrix representation of systems least squares)` gives $\sqrt{n}(\widehat{\beta} - \beta) = \widehat{𝑸}^{-1}\bigl(\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}e _ {i}\bigr)$, so `Theorem 6.7` and `Theorem 5.2` yield $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} 𝑸^{-1}Z \sim \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1}) = \mathrm{N}(0, 𝑽 _ {\beta})$.

**Note.** The book defers the proof to Exercise 11.4, which is marked UNVERIFIED (an exercise posed without a solution). Section 11.5 precedes the box with the central limit theorem for the stacked score vector n^{-1/2} sum\_{i=1}^n X_bar_i' e_i ->\_d N(0, Omega). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 351-359; manuscript p. 312.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L1591-L2010)
