[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 4 of 9

### Theorem 14.15

**Depends on:** Definition 14.2, Definition (14.11 normalized sample mean), Definition (14.12 strong mixing and beta-mixing), Definition (14.13 long-run variance), Result (14.13 convergence of normalized sample mean variance), Theorem 14.2, Theorem 14.5, Theorem 14.11, Theorem 14.13, hansen_2022_probabilitystatistics :: Theorem 8.4, Result (Markov's Inequality (standard form) B.36), Result (Triangle Inequality B.1)

**Regime.** strictly stationary mean-zero vector u_t with strong mixing coefficients alpha(ell), E&#124;&#124;u_t&#124;&#124;^r < infty for some r > 2, and sum\_{ell=0}^infty alpha(ell)^{1-2/r} < infty

**Delivers.** convergence of long-run variance series (14.17) and asymptotic normality S_n = n^{-1/2} sum\_{t=1}^n u_t ->\_d N(0, Omega)

**Statement.**
**Theorem 14.15** If $u _ {t}$ is strictly stationary with mixing coefficients $\alpha(\ell), 𝔼\left[u _ {t}\right]=$ 0 , for some $r\gt2, 𝔼\left\Vert u _ {t}\right\Vert^{r}\lt\infty$ and $\sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-2 / r}\lt\infty$, then (14.17) is convergent and $S _ {n}=n^{-1 / 2} \sum _ {t=1}^{n} u _ {t} \xrightarrow[d]{ } \mathrm{N}(0, \Omega)$.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right] \rightarrow \sum _ {\ell=-\infty}^{\infty} \Gamma(\ell) \stackrel{\text { def }}{=} \Omega . \qquad (14.17)
$$

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

**Proof.**
By the Cramér-Wold device (Theorem 8.4 of *Probability and Statistics for Economists*) it is sufficient to prove the result for the scalar case. Our proof method is based on a MDS approximation. The trick is to establish the relationship

$$
    u _ {t}=e _ {t}+Z _ {t}-Z _ {t+1} \qquad (14.74)
$$

where $e _ {t}$ is a strictly stationary and ergodic MDS with $𝔼\left[e _ {t}^{2}\right]=\Omega$ and $𝔼\left\vert Z _ {t}\right\vert\lt\infty$. Defining $S _ {n}^{e}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} e _ {t}$, we have

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n}\left(e _ {t}+Z _ {t}-Z _ {t+1}\right)=S _ {n}^{e}+\frac{Z _ {1}}{\sqrt{n}}-\frac{Z _ {n+1}}{\sqrt{n}} . \qquad (14.75)
$$

The first component on the right side is asymptotically $\mathrm{N}(0, \Omega)$ by the MDS CLT (Theorem 14.11). The second and third terms are $o _ {p}(1)$ by Markov's inequality (B.36).

The desired relationship (14.74) holds as follows. Set $ℱ _ {t}=\sigma\left(\ldots, u _ {t-1}, u _ {t}\right)$,

$$
    e _ {t}=\sum _ {\ell=0}^{\infty}\left(𝔼\left[u _ {t+\ell} \mid ℱ _ {t}\right]-𝔼\left[u _ {t+\ell} \mid ℱ _ {t-1}\right]\right) \qquad (14.76)
$$

and

$$
    Z _ {t}=\sum _ {\ell=0}^{\infty} 𝔼\left[u _ {t+\ell} \mid ℱ _ {t-1}\right] .
$$

You can verify that these definitions satisfy (14.74) given $𝔼\left[u _ {t} \mid ℱ _ {t}\right]=u _ {t}$. The variable $Z _ {t}$ has a finite expectation because by the triangle inequality (B.1), Theorem 14.13.3, and the assumptions

$$
    𝔼\left\vert Z _ {t}\right\vert=𝔼\left\vert\sum _ {\ell=0}^{\infty} 𝔼\left[u _ {t+\ell} \mid ℱ _ {t-1}\right]\right\vert \leq 6\left(𝔼\left\vert u _ {t}\right\vert^{r}\right)^{1 / r} \sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-1 / r}\lt\infty,
$$

the final inequality because $\sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-2 / r}\lt\infty$ implies $\sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-1 / r}\lt\infty$.

The series $e _ {t}$ in (14.76) has a finite expectation by the same calculation as for $Z _ {t}$. It is a MDS since by iterated expectations

$$
    \begin{aligned}
    𝔼\left[e _ {t} \mid ℱ _ {t-1}\right] & =𝔼\left[\sum _ {\ell=0}^{\infty}\left(𝔼\left[u _ {t+\ell} \mid ℱ _ {t}\right]-𝔼\left[u _ {t+\ell} \mid ℱ _ {t-1}\right]\right) \mid ℱ _ {t-1}\right] \cr
    & =\sum _ {\ell=0}^{\infty}\left(𝔼\left[𝔼\left[u _ {t+\ell} \mid ℱ _ {t}\right] \mid ℱ _ {t-1}\right]-𝔼\left[𝔼\left[u _ {t+\ell} \mid ℱ _ {t-1}\right] \mid ℱ _ {t-1}\right]\right) \cr
    & =\sum _ {\ell=0}^{\infty}\left(𝔼\left[u _ {t+\ell} \mid ℱ _ {t-1}\right]-𝔼\left[u _ {t+\ell} \mid ℱ _ {t-1}\right]\right) \cr
    & =0 .
    \end{aligned}
$$

It is strictly stationary and ergodic by Theorem 14.2 because it is a function of the history $\left(\ldots, u _ {t-1}, u _ {t}\right)$.

The proof is completed by showing that $e _ {t}$ has a finite variance which equals $\Omega$. The trickiest step is to show that $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]\lt\infty$. Since

$$
    𝔼\left\vert S _ {n}\right\vert \leq \sqrt{\mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]} \rightarrow \sqrt{\Omega}
$$

(as shown in (14.17)) it follows that $𝔼\left\vert S _ {n}\right\vert \leq 2 \sqrt{\Omega}$ for $n$ sufficiently large. Using (14.75) and $𝔼\left\vert Z _ {t}\right\vert\lt\infty$, for $n$ sufficiently large,

$$
    𝔼\left\vert S _ {n}^{e}\right\vert \leq 𝔼\left\vert S _ {n}\right\vert+\frac{𝔼\left\vert Z _ {1}\right\vert}{\sqrt{n}}+\frac{𝔼\left\vert Z _ {n+1}\right\vert}{\sqrt{n}} \leq 3 \sqrt{\Omega} . \qquad (14.77)
$$

Now define $e _ {B t}=e _ {t} \mathbb{1}\left\lbrace\left\vert e _ {t}\right\vert \leq B\right\rbrace-𝔼\left[e _ {t} \mathbb{1}\left\lbrace\left\vert e _ {t}\right\vert \leq B\right\rbrace \mid ℱ _ {t-1}\right]$ which is a bounded MDS. By Theorem 14.11, $\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} e _ {B t} \xrightarrow{d} \mathrm{\nobreakspace N}\left(0, \sigma _ {B}^{2}\right)$ where $\sigma _ {B}^{2}=𝔼\left[e _ {B t}^{2}\right]$. Since the sequence is uniformly integrable this implies

$$
    𝔼\left\vert\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} e _ {B t}\right\vert \longrightarrow 𝔼\left\vert\mathrm{N}\left(0, \sigma _ {B}^{2}\right)\right\vert=\sqrt{\frac{2}{\pi}} \sigma _ {B} \qquad (14.78)
$$

using $𝔼\vert\mathrm{N}(0,1)\vert=2 / \pi$. We want to show that $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]\lt\infty$. Suppose not. Then $\sigma _ {B} \rightarrow \infty$ as $B \rightarrow \infty$, so there will be some $B$ sufficiently large such that the right-side of (14.78) exceeds the right-side of (14.77). This is a contradiction. We deduce that $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]\lt\infty$.

Examining (14.75), we see that since $\mathop{\mathrm{var}}\nolimits\left[S _ {n}\right] \rightarrow \Omega\lt\infty$ and $\mathop{\mathrm{var}}\nolimits\left[S _ {n}^{e}\right]=\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]\lt\infty$ then $\mathop{\mathrm{var}}\nolimits\left[Z _ {1}-Z _ {n+1}\right] / n\lt$ $\infty$. Since $Z _ {t}$ is stationary, we deduce that $\mathop{\mathrm{var}}\nolimits\left[Z _ {1}-Z _ {n+1}\right]\lt\infty$. Equation (14.75) implies $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\mathop{\mathrm{var}}\nolimits\left[S _ {n}^{e}\right]=$ $\mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]+o(1) \rightarrow \Omega$. We deduce that $\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]=\Omega$ as claimed.

**Note (printed slip).** In the proof, the claim that $e _ {t}$ in (14.76) is 'strictly stationary and ergodic by Theorem 14.2' cites Theorem 14.2 (which gives strict stationarity alone); Theorem 14.5 gives both strict stationarity and ergodicity for transformations of histories.

**Note (printed slip).** Following equation (14.78) in the proof, the text prints $\text{'}𝔼\vert\mathrm{N}(0,1)\vert=2/\pi$'; read $\text{'}𝔼\vert\mathrm{N}(0,1)\vert=\sqrt{2/\pi}$', matching (14.78).

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.15): This mixing CLT is a stationary special case of Gordin (1969), Ibragimov (1962), and Herrndorf (1984, Corollary 2) (see Hall and Heyde (1980, Theorem 5.4), and Davidson (1994, Corollary 24.7) under a stronger mixing-size condition). Two genuine mathematical gaps in the printed proof on pp. 502–504 must be repaired for Lean 4 formal verification: (1) *Vector reduction via Cramér-Wold*: `Theorem 14.15` is stated for $Y _ t \in ℝ^m$, whereas the printed proof treats scalar $u _ t = Y _ t - \mu$. For general $m \ge 1$, fix $\lambda \in ℝ^m \setminus \lbrace0\rbrace$ and set $u _ t := \lambda'(Y _ t - \mu) \in ℝ$; by `Theorem 14.5` and `Theorem 14.12` ($k = 0$), $(u _ t) _ {t \in ℤ}$ is strictly stationary with mixing coefficients $\alpha _ u(\ell) \le \alpha _ Y(\ell)$ satisfying $\sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 2/r} \lt \infty$, $𝔼\vert u _ t\vert^r \le \Vert\lambda\Vert^r 𝔼\Vert Y _ t - \mu\Vert^r \lt \infty$ (by Minkowski's inequality, $(𝔼\Vert Y _ t - \mu\Vert^r)^{1/r} \le 2(𝔼\Vert Y _ t\Vert^r)^{1/r} \lt \infty$), and scalar long-run variance $\Omega _ u = \sum _ {\ell=-\infty}^\infty \mathop{\mathrm{cov}}\nolimits(u _ t, u _ {t-\ell}) = \lambda'\Omega\lambda$, so proving the scalar case for every $\lambda \in ℝ^m$ establishes the $m$-dimensional result via the Cramér-Wold device (`hansen_2022_probabilitystatistics :: Theorem 8.4`) and entrywise Davydov bound $\Vert\Gamma(\ell)\Vert _ F \le m \max _ {a,b} \vert\mathop{\mathrm{cov}}\nolimits(Y _ {at}, Y _ {b,t-\ell})\vert \le 8m(𝔼\Vert Y _ 0 - \mu\Vert^r)^{2/r}\alpha(\ell)^{1-2/r}$, which gives $\sum _ {\ell=-\infty}^\infty \Vert\Gamma(\ell)\Vert _ F \lt \infty$. (2) *Critical repair of the* $L^2$*-integrability and variance identification* $\mathop{\mathrm{var}}\nolimits[e _ t] = \Omega$ *on pp. 503–504*: In the printed proof, $e _ t := \sum _ {\ell=0}^\infty (𝔼[u _ {t+\ell} \mid ℱ _ t] - 𝔼[u _ {t+\ell} \mid ℱ _ {t-1}])$ converges in $L^1$ because by `Theorem 14.13`(3), $\sum _ {\ell=0}^\infty 𝔼\vert 𝔼[u _ {t+\ell} \mid ℱ _ t]\vert \le 6\Vert u _ 0\Vert _ r \sum _ {\ell=0}^\infty \alpha(\ell)^{1-1/r} \lt \infty$ (note $\alpha(\ell)^{1-1/r} \le \alpha(\ell)^{1-2/r}$ since $\alpha(\ell) \le 1/4 \lt 1$, so $\sum _ {\ell=1}^\infty \alpha(\ell)^{1-1/r} \lt \infty$ follows from $\sum _ {\ell=1}^\infty \alpha(\ell)^{1-2/r} \lt \infty$, whereas $Z _ t = \sum _ {\ell=1}^\infty 𝔼[u _ {t+\ell-1} \mid ℱ _ {t-1}]$ need NOT be in $L^2$ under $\sum _ \ell \alpha(\ell)^{1-2/r} \lt \infty$, since the $L^2$ analogue of `Theorem 14.13`(3) only bounds $\Vert 𝔼[u _ {t+\ell} \mid ℱ _ t]\Vert _ 2 \le 8\Vert u _ 0\Vert _ r \alpha(\ell)^{1/2 - 1/r}$, whose sum can diverge!). The printed contradiction argument for $𝔼[e _ t^2] \lt \infty$ on lines 2514–2522 truncates $e _ {Bt} = e _ t \mathbb{1}\lbrace\vert e _ t\vert \le B\rbrace - 𝔼[e _ t \mathbb{1}\lbrace\vert e _ t\vert \le B\rbrace \mid ℱ _ {t-1}]$, notes $n^{-1/2}\sum _ {t=1}^n e _ {Bt} \xrightarrow{d} \mathrm{N}(0, \sigma _ B^2)$, and asserts this contradicts $𝔼\vert n^{-1/2}\sum _ {t=1}^n e _ t\vert \le 3\sqrt{\Omega}$ as $B \to \infty$—which has TWO gaps: (a) $𝔼\vert S _ n^{e _ B}\vert \to \sqrt{2/\pi}\sigma _ B$ does NOT lower-bound $𝔼\vert S _ n^e\vert$ because one has no $o(1)$ bound on $𝔼\vert n^{-1/2}\sum _ {t=1}^n (e _ t - e _ {Bt})\vert$ without ALREADY knowing $e _ t \in L^2$! (b) Even once $𝔼[e _ t^2] \lt \infty$ holds, line 2522 writes $\mathop{\mathrm{var}}\nolimits[n^{-1/2}\sum _ {t=1}^n u _ t] = \mathop{\mathrm{var}}\nolimits[e _ t] + o(1)$ from $n^{-1/2}\sum _ {t=1}^n u _ t = n^{-1/2}\sum _ {t=1}^n e _ t + n^{-1/2}(Z _ 1 - Z _ {n+1})$, which is invalid unless $Z _ 1 \in L^2$ (not guaranteed!). Here is the complete, rigorous finite-horizon coboundary proof of both $e _ 0 \in L^2$ and $\mathop{\mathrm{var}}\nolimits[e _ 0] = \Omega$ (cf. Hall and Heyde (1980, Theorem 5.4), Gordin (1969)): For each integer $L \ge 0$, define the $\text{finite-}L$ partial MDS sum $e _ {t,L} := \sum _ {\ell=0}^L (𝔼[u _ {t+\ell} \mid ℱ _ t] - 𝔼[u _ {t+\ell} \mid ℱ _ {t-1}]) \in L^r \subseteq L^2$, partial coboundary $Z _ {t,L} := \sum _ {\ell=1}^L 𝔼[u _ {t+\ell-1} \mid ℱ _ {t-1}] \in L^r \subseteq L^2$ (finite sum of $L^r$ terms, since conditional expectation is an $L^r$-contraction by Conditional Jensen's inequality `Result (Conditional Jensen's Inequality B.28)`!), and tail predictor $w _ {t,L} := 𝔼[u _ {t+L+1} \mid ℱ _ t] \in L^r \subseteq L^2$. Exact finite telescoping gives $e _ {t,L} = u _ t - w _ {t-1,L} - Z _ {t,L} + Z _ {t+1,L}$ for every $t$ and $L$. Summing over $t = 1, \dots, n$ and dividing by $\sqrt{n}$ gives $n^{-1/2}\sum _ {t=1}^n e _ {t,L} = n^{-1/2}\sum _ {t=1}^n u _ t - n^{-1/2}\sum _ {t=1}^n w _ {t-1,L} + n^{-1/2}(Z _ {n+1,L} - Z _ {1,L})$, where EVERY term is genuinely in $L^2(\Omega, ℱ, ℙ)$! Now bound $\mathop{\mathrm{var}}\nolimits[n^{-1/2}\sum _ {t=1}^n w _ {t,L}]$ uniformly in $n$: for any $k \ge 0$, since $w _ {t-k,L}$ is $ℱ _ {t-k}$-measurable ($ℱ _ {t-k} \subseteq ℱ _ t$) with $\Vert w _ {t-k,L}\Vert _ r = \Vert 𝔼[u _ {t-k+L+1} \mid ℱ _ {t-k}]\Vert _ r \le \Vert u _ 0\Vert _ r$ and $𝔼[w _ {t,L}] = 𝔼[u _ 0] = 0$, the tower property and Davydov's inequality `Theorem 14.13`(2) with exponents $(r, r, \frac{r}{r-2})$ give $\vert 𝔼[w _ {t,L}w _ {t-k,L}]\vert$ ${} = \vert 𝔼[u _ {t+L+1} w _ {t-k,L}]\vert$ ${} = \vert\mathop{\mathrm{cov}}\nolimits(w _ {t-k,L}, u _ {t+L+1})\vert$ ${} \le 8\Vert w _ {t-k,L}\Vert _ r \Vert u _ {t+L+1}\Vert _ r \alpha(L + 1 + k)^{1 - 2/r}$ ${} \le 8\Vert u _ 0\Vert _ r^2 \alpha(L + 1 + k)^{1 - 2/r}$! Hence for EVERY $n \ge 1$ and $L \ge 0$, $\mathop{\mathrm{var}}\nolimits\big[n^{-1/2}\sum _ {t=1}^n w _ {t,L}\big] \le \sum _ {k=-(n-1)}^{n-1} \vert 𝔼[w _ {0,L}w _ {-k,L}]\vert \le 16\Vert u _ 0\Vert _ r^2 \sum _ {m=L+1}^\infty \alpha(m)^{1 - 2/r} =: \delta _ L$, where $\lim _ {L \to \infty} \delta _ L = 0$ by $\sum _ {m=1}^\infty \alpha(m)^{1 - 2/r} \lt \infty$! For fixed $L$ (and fixed $M \gt L$), since $(e _ {t,L}) _ {t \in ℤ}$ and $(e _ {t,M} - e _ {t,L}) _ {t \in ℤ}$ are stationary $L^2$-MDS sequences (`Theorem 14.10`(2)) while $Z _ {1,L}, Z _ {n+1,L} \in L^2$ have fixed norm $\Vert Z _ {1,L}\Vert _ 2 \lt \infty$ so $\Vert n^{-1/2}(Z _ {1,L} - Z _ {n+1,L})\Vert _ 2 \le 2n^{-1/2}\Vert Z _ {1,L}\Vert _ 2 \to 0$ as $n \to \infty$, we have $\Vert e _ {0,M} - e _ {0,L}\Vert _ 2 = \lim _ {n \to \infty} \Vert n^{-1/2}\sum _ {t=1}^n (e _ {t,M} - e _ {t,L})\Vert _ 2 = \lim _ {n \to \infty} \Vert n^{-1/2}\sum _ {t=1}^n (w _ {t-1,L} - w _ {t-1,M})\Vert _ 2 \le \delta _ L^{1/2} + \delta _ M^{1/2} \to 0$ as $L, M \to \infty$! By completeness of $L^2(\Omega, ℱ, ℙ)$, $(e _ {0,L}) _ {L \ge 0}$ converges in $L^2$ to a limit $\widetilde{e} _ 0 \in L^2$, which equals the $L^1$-limit $e _ 0$ $ℙ$-a.s., proving $𝔼[e _ 0^2] \lt \infty$! Moreover, in the identity $\Vert n^{-1/2}\sum _ {t=1}^n u _ t\Vert _ 2 - \Vert e _ {0,L}\Vert _ 2$, triangle inequality in $L^2$ gives $\big\vert\Vert n^{-1/2}\sum _ {t=1}^n u _ t\Vert _ 2 - \Vert e _ {0,L}\Vert _ 2\big\vert \le \Vert n^{-1/2}\sum _ {t=1}^n w _ {t-1,L}\Vert _ 2 + 2n^{-1/2}\Vert Z _ {1,L}\Vert _ 2 \le \delta _ L^{1/2} + 2n^{-1/2}\Vert Z _ {1,L}\Vert _ 2$; letting $n \to \infty$ first (`Result (14.13 convergence of normalized sample mean variance)` gives $\Vert n^{-1/2}\sum _ {t=1}^n u _ t\Vert _ 2 \to \sqrt{\Omega}$) yields $\vert\sqrt{\Omega} - \Vert e _ {0,L}\Vert _ 2\vert \le \delta _ L^{1/2}$, and letting $L \to \infty$ yields $\Vert e _ 0\Vert _ 2 = \sqrt{\Omega}$, i.e., $\mathop{\mathrm{var}}\nolimits[e _ 0] = \Omega$! Finally, $(e _ t, ℱ _ t)$ is a strictly stationary ergodic (`Theorem 14.8` + Borel-measurable $L^2$-subsequence construction as in `Theorem 14.5`) MDS with $\mathop{\mathrm{var}}\nolimits[e _ t] = \Omega$, so `Theorem 14.11` gives $n^{-1/2}\sum _ {t=1}^n e _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$, while $n^{-1/2}(Z _ 1 - Z _ {n+1}) \xrightarrow{p} 0$ since $Z _ 1, Z _ {n+1} \in L^1$ share the same law so $ℙ(\vert Z _ 1 - Z _ {n+1}\vert \gt \epsilon\sqrt{n}) \le 2ℙ(\vert Z _ 1\vert \gt \frac{1}{2}\epsilon\sqrt{n}) \to 0$; Slutsky's theorem concludes $n^{-1/2}\sum _ {t=1}^n u _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$.

**Note.** Section 14.13 CLT for Correlated Observations. Source passage: Ch_14/Ch_14.md, lines 544-544; proof lines 2455-2522; manuscript p. 460.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Gordin, Mikhail I. (1969): “The central limit theorem for stationary processes,” *Soviet Mathematics Doklady*, 10, 1174-1176. · No DOI, ISBN or JSTOR identifier found. (3) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (5) Herrndorf, Norbert (1984): “A functional central limit theorem for weakly dependent sequences of random variables,” *The Annals of Probability*, 12, 141-153. · [DOI 10.1214/aop/1176993379](https://doi.org/10.1214/aop/1176993379) (6) Ibragimov, Ildar A. (1962): “Some limit theorems for stationary processes,” *Theory of Probability and Its Applications*, 7, 349-382. · [DOI 10.1137/1107036](https://doi.org/10.1137/1107036)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MixingCLT.lean#L162-L224)

---

### Definition (14.14 linear projection onto infinite past history)

**Depends on:** Definition 14.1

**Statement.**
This idea extends to any Hilbert space including the infinite past history $\widetilde{Y} _ {t-1}=\left(\ldots, Y _ {t-2}, Y _ {t-1}\right)$. From the projection theorem for Hilbert spaces (see Theorem 2.3.1 of Brockwell and Davis (1991)) the projection $𝒫 _ {t-1}\left[Y _ {t}\right]=𝒫\left[Y _ {t} \mid \widetilde{Y} _ {t-1}\right]$ of $Y _ {t}$ onto $\widetilde{Y} _ {t-1}$ is unique and has a unique projection error

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

**Note (addendum).** Mathematical completion: Formalizing $𝒫 _ {t-1}[Y _ t]$ without circularly assuming an $\mathop{\mathrm{AR}}\nolimits(\infty)$ series requires finite second moments $𝔼[Y _ t^2] \lt \infty$ so each $Y _ t$ belongs to the real Hilbert space $L^2(\Omega, ℱ, ℙ)$ with inner product $\langle U, V \rangle = 𝔼[UV]$. Define the closed past linear subspace $ℳ _ {t-1} := \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ {t-\ell} : \ell \ge 1\rbrace) \subseteq L^2(\Omega, ℱ, ℙ)$. By the Hilbert-space Orthogonal Projection Theorem (Brockwell and Davis (1991, Theorem 2.3.1)), there exists a $ℙ$-a.s. unique element $𝒫 _ {t-1}[Y _ t] \in ℳ _ {t-1}$ minimizing $𝔼[(Y _ t - Z)^2]$ over all $Z \in ℳ _ {t-1}$, uniquely characterized by the orthogonality conditions $𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])Z] = 0$ for every $Z \in ℳ _ {t-1}$ (equivalently $𝔼[e _ t] = 0$ and $𝔼[e _ t Y _ {t-\ell}] = 0$ for all ${\ell \ge 1}$, where $e _ t = Y _ t - 𝒫 _ {t-1}[Y _ t]$). When $Y _ t$ is non-Gaussian, $𝒫 _ {t-1}[Y _ t]$ need not equal the nonlinear conditional expectation $𝔼[Y _ t \mid ℱ _ {t-1}]$, which projects onto the larger closed subspace $L^2(\Omega, \sigma(Y _ {t-1}, Y _ {t-2}, \dots), ℙ) \supseteq ℳ _ {t-1}$ (`Theorem 2.7`).

**Note.** Section 14.14 Linear Projection. Source passage: Ch_14/Ch_14.md, lines 562-566; manuscript p. 460.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Theorem 14.16

**Depends on:** Definition 14.1, Definition 14.2, Definition (14.14 linear projection onto infinite past history), Theorem 14.2

**Regime.** covariance stationary scalar Y_t in R (plus strict stationarity for the final assertion)

**Delivers.** orthogonal projection decomposition Y_t = P\_{t-1}[Y_t] + e_t with mean-zero serially uncorrelated finite-variance error e_t (and strict stationarity of e_t when Y_t is strictly stationary)

**Statement.**
**Theorem 14.16** If $Y _ {t} \in ℝ$ is covariance stationary it has the projection equation

$$
    Y _ {t}=𝒫 _ {t-1}\left[Y _ {t}\right]+e _ {t} .
$$

The projection error $e _ {t}$ satisfies

$$
    \begin{aligned}
    𝔼\left[e _ {t}\right] & =0 \cr
    𝔼\left[e _ {t-j} e _ {t}\right] & =0 \quad j \geq 1
    \end{aligned}
$$

and

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

If $Y _ {t}$ is strictly stationary then $e _ {t}$ is strictly stationary.

**Referenced equations:**

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

**Proof.**
The projection error is mean zero, has finite variance $\sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty$, and is serially uncorrelated. By Theorem 14.2, if $Y _ {t}$ is strictly stationary then $𝒫 _ {t-1}\left[Y _ {t}\right]$ and $e _ {t}$ are strictly stationary.

The property (14.18) implies that the projection errors are serially uncorrelated. We state these results formally.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.16): Assume $(Y _ t) _ {t \in ℤ}$ is scalar covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$, mean $\mu$, autocovariance $\gamma(k){}$) and define $e _ t := Y _ t - 𝒫 _ {t-1}[Y _ t] \in L^2(\Omega, ℱ, ℙ)$ via Hilbert-space orthogonal projection onto $ℳ _ {t-1} = \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ {t-k} : k \ge 1\rbrace)$ (Brockwell and Davis (1991, Theorem 2.3.1)). (1)–(2) *Zero mean and serial uncorrelatedness*: Because $e _ t \perp ℳ _ {t-1}$ and $1 \in ℳ _ {t-1}$, $𝔼[e _ t] = \langle e _ t, 1 \rangle = 0$. For every integer $k \ge 1$, we have $Y _ {t-k} \in ℳ _ {t-1}$ and $ℳ _ {t-k-1} \subseteq ℳ _ {t-1}$, so $𝒫 _ {t-k-1}[Y _ {t-k}] \in ℳ _ {t-1}$ and therefore $e _ {t-k} = Y _ {t-k} - 𝒫 _ {t-k-1}[Y _ {t-k}] \in ℳ _ {t-1}$; orthogonality $e _ t \perp ℳ _ {t-1}$ immediately gives $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 𝔼[e _ t e _ {t-k}] = 0$ for all $k \ge 1$ (and by symmetry for all $k \le -1$). (3) *Finite time-invariant variance*: For each $p \ge 1$, let $ℳ _ {t-1}^{(p)} := \mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-1}, \dots, Y _ {t-p}\rbrace$ and $e _ t^{(p)} := Y _ t - 𝒫 _ {ℳ _ {t-1}^{(p)}}[Y _ t]$. Since $\bigcup _ {p=1}^\infty ℳ _ {t-1}^{(p)}$ is dense in $ℳ _ {t-1}$, monotone subspace approximation in Hilbert space gives $\Vert e _ t^{(p)} - e _ t\Vert _ {L^2} \to 0$ as $p \to \infty$. By covariance stationarity of $Y _ t$, the finite-dimensional Gram matrix of $(1, Y _ {t-1}, \dots, Y _ {t-p})'$ and cross-moments with $Y _ t$ depend only on $\mu, \gamma(0), \dots, \gamma(p)$ and not on $t$; using the deterministic Moore-Penrose minimum-norm coefficient vector $c^{(p)} \in ℝ^{p+1}$ gives $e _ t^{(p)} = Y _ t - c _ 0^{(p)} - \sum _ {j=1}^p c _ j^{(p)}Y _ {t-j}$ with variance $\sigma _ p^2 := 𝔼[(e _ t^{(p)})^2]$ independent of $t$. Passing to the $L^2$ limit yields $\sigma^2 := 𝔼[e _ t^2] = \lim _ {p \to \infty} \sigma _ p^2$ independent of $t$, and by Pythagoras's theorem on $Y _ t - \mu = (𝒫 _ {t-1}[Y _ t] - \mu) + e _ t$, $0 \le \sigma^2 \le 𝔼[(Y _ t - \mu)^2] = \gamma(0) \lt \infty$. (4)–(5) *Strict stationarity and ergodicity*: In parts 4 and 5, $(Y _ t) _ {t \in ℤ}$ must still satisfy $𝔼[Y _ t^2] \lt \infty$ in addition to strict stationarity (otherwise $𝒫 _ {t-1}[Y _ t]$ is undefined, e.g., i.i.d. Cauchy). Since $\Vert e _ 0^{(p)} - e _ 0\Vert _ {L^2} \to 0$, choose a deterministic subsequence $p _ r \uparrow \infty$ with $\sum _ {r=1}^\infty \Vert e _ 0^{(p _ r)} - e _ 0\Vert _ {L^2}^2 \lt \infty$, so $e _ 0^{(p _ r)} \to e _ 0$ $ℙ$-a.s.; by strict stationarity of $Y _ t$, $(Y _ t, Y _ {t-1}, \dots) \stackrel{d}{=} (Y _ 0, Y _ {-1}, \dots)$ implies $\sum _ {r=1}^\infty \Vert e _ t^{(p _ r)} - e _ t\Vert _ {L^2}^2 \lt \infty$ and hence $e _ t^{(p _ r)} \to e _ t$ $ℙ$-a.s. for every $t \in ℤ$. Defining the single Borel-measurable function $\phi : ℝ^{ℕ _ 0} \to ℝ$ by $\phi(u _ 0, u _ 1, \dots) := \limsup _ {r \to \infty} (u _ 0 - c _ 0^{(p _ r)} - \sum _ {j=1}^{p _ r} c _ j^{(p _ r)}u _ j)$ when this limit exists finitely and ${0}$ otherwise, on a full-measure event $\bigcap _ {t \in ℤ} \Omega _ t$ we have $e _ t = \phi(Y _ t, Y _ {t-1}, \dots)$ for all $t \in ℤ$, so `Theorem 14.2` proves strict stationarity in part 4 and `Theorem 14.5` proves ergodicity in part 5.

**Note.** Justified immediately prior to the theorem box from the Hilbert space projection theorem (citing Theorem 2.3.1 of Brockwell and Davis, 1991) and Theorem 14.2. Section 14.14 Linear Projection. Source passage: Ch_14/Ch_14.md, lines 572-593; proof lines 568-570; manuscript p. 461.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/InnovationLaw.lean#L88-L129)

---

### Definition 14.6

**Depends on:** none

**Statement.**
**Definition 14.6** The process $e _ {t}$ is **white noise** if $𝔼\left[e _ {t}\right]=0, 𝔼\left[e _ {t}^{2}\right]=\sigma^{2}\lt\infty$, and $\mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-k}\right)=0$ for $k \neq 0$.

**Note (addendum).** Mathematical completion: In standard time-series terminology (Brockwell and Davis (1991, Definition 3.1.1)), `Definition 14.6` defines *weak white noise* $e _ t \sim \mathrm{WN}(0, \sigma^2)$: $𝔼[e _ t^2] \lt \infty$, $𝔼[e _ t] = 0$, $\mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \in [0, \infty)$ independent of $t$, and $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 0$ for all $k \in ℤ \setminus \lbrace0\rbrace$ (so every weak white noise is covariance stationary with $\gamma(0) = \sigma^2$ and $\gamma(k) = 0$ for $k \ne 0$). Note the strict inclusion hierarchy: $\text{i.i.d. }(0, \sigma^2) \subsetneq \text{homoskedastic MDS }(0, \sigma^2) \subsetneq \text{stationary } L^2\text{-MDS }(0, \sigma^2) \subsetneq \mathrm{WN}(0, \sigma^2)$, witnessed by `Example (14.10 MDS that is not iid)` and `Example (14.10 serially uncorrelated non-MDS)`.

**Note.** Section 14.15 White Noise. Source passage: Ch_14/Ch_14.md, lines 599-599; manuscript p. 461.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Theorem 14.17

**Depends on:** Definition 14.1, Definition 14.6, Definition (14.14 linear projection onto infinite past history), Theorem 14.16

**Regime.** covariance stationary scalar Y_t with positive projection error variance sigma^2 > 0 in (14.19)

**Delivers.** Wold decomposition Y_t = mu_t + sum\_{j=0}^infty b_j e\_{t-j} with b_0 = 1, sum\_{j=1}^infty b_j^2 < infty, white noise projection errors e_t, and deterministic component mu_t = lim\_{m->infty} P\_{t-m}[Y_t]

**Statement.**
**Theorem 14.17 The Wold Decomposition** If $Y _ {t}$ is covariance stationary and $\sigma^{2}\gt0$ where $\sigma^{2}$ is the projection error variance (14.19), then $Y _ {t}$ has the linear representation

$$
    Y _ {t}=\mu _ {t}+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j} \qquad (14.20)
$$

where $e _ {t}$ are the white noise projection errors (14.18), $b _ {0}=1$,

$$
    \sum _ {j=1}^{\infty} b _ {j}^{2}\lt\infty, \qquad (14.21)
$$

and

$$
    \mu _ {t}=\lim _ {m \rightarrow \infty} 𝒫 _ {t-m}\left[Y _ {t}\right] . \qquad (14.22)
$$

**Referenced equations:**

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

**Proof.**
(Sketch) Consider the projection of $Y _ {t}$ onto $\left(\ldots, e _ {t-1}, e _ {t}\right)$. Since the projection errors $e _ {t}$ are uncorrelated, the coefficients of this projection are the bivariate projection coefficients $b _ {j}=$ $𝔼\left[Y _ {t} e _ {t-j}\right] / 𝔼\left[e _ {t-j}^{2}\right]$. The leading coefficient is

$$
    b _ {0}=\frac{𝔼\left[Y _ {t} e _ {t}\right]}{\sigma^{2}}=\frac{\sum _ {j=1}^{\infty} \alpha _ {j} 𝔼\left[Y _ {t-j} e _ {t}\right]+𝔼\left[e _ {t}^{2}\right]}{\sigma^{2}}=1
$$

using Theorem 14.16. By Bessel's Inequality (Brockwell and Davis, 1991, Corollary 2.4.1),

$$
    \sum _ {j=1}^{\infty} b _ {j}^{2}=\sigma^{-4} \sum _ {j=1}^{\infty}\left(𝔼\left[Y _ {t} e _ {t}\right]\right)^{2} \leq \sigma^{-4}\left(𝔼\left[Y _ {t}^{2}\right]\right)^{2}\lt\infty
$$

because $𝔼\left[Y _ {t}^{2}\right]\lt\infty$ by the assumption of covariance stationarity.

The error from the projection of $Y _ {t}$ onto $\left(\ldots, e _ {t-1}, e _ {t}\right)$ is $\mu _ {t}=Y _ {t}-\sum _ {j=0}^{\infty} b _ {j} e _ {t-j}$. The fact that this can be written as (14.22) is technical. See Theorem 5.7.1 of Brockwell and Davis (1991).

**Note (printed slip).** In the Bessel's inequality display of the proof sketch, the sum prints $\sum _ {j=1}^{\infty}(𝔼[Y _ {t}e _ {t}])^{2} \leq \sigma^{-4}(𝔼[Y _ {t}^{2}])^{2}$; read $\sum _ {j=1}^{\infty}(𝔼[Y _ {t}e _ {t-j}])^{2}$ (with Bessel's inequality giving $\sum _ {j=1}^{\infty} b _ {j}^{2} \leq \sigma^{-2}𝔼[Y _ {t}^{2}] \lt \infty$).

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.17): Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$) with Wold innovation $e _ t = Y _ t - 𝒫 _ {t-1}[Y _ t]$ and $\sigma^2 = 𝔼[e _ t^2] \lt \infty$ (`Theorem 14.16`; Brockwell and Davis (1991, Theorem 5.7.1)). Let $ℳ _ s := \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ {s-\ell} : \ell \ge 0\rbrace)$ for $s \in ℤ$. For every $s \in ℤ$, $e _ s = Y _ s - 𝒫 _ {s-1}[Y _ s] \in ℳ _ s$ and $e _ s \perp ℳ _ {s-1}$; conversely, every generator of $ℳ _ s$ is either in $ℳ _ {s-1}$ or equals $Y _ s = 𝒫 _ {s-1}[Y _ s] + e _ s \in ℳ _ {s-1} + \mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$, and since $ℳ _ {s-1}$ is closed and $\mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$ is finite-dimensional, $ℳ _ {s-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$ is already closed in $L^2$, giving the exact orthogonal direct sum $ℳ _ s = ℳ _ {s-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace e _ s\rbrace$. Iterating this decomposition $m \ge 1$ times from $s = t$ down to $s = t - m + 1$ yields the pairwise-orthogonal direct sum $ℳ _ t = ℳ _ {t-m} \oplus \bigoplus _ {j=0}^{m-1} \mathop{\mathrm{span}}\nolimits\lbrace e _ {t-j}\rbrace$. Consider two cases: (i) If $\sigma^2 = 0$, then $e _ s = 0$ $ℙ$-a.s. for all $s \in ℤ$, so $ℳ _ t = ℳ _ {t-m}$ for all $m \ge 1$, $𝒫 _ {t-m}[Y _ t] = Y _ t$ $ℙ$-a.s., and setting $b _ 0 := 1$, $b _ j := 0$ ($j \ge 1$) trivially satisfies the finite decomposition $Y _ t = \sum _ {j=0}^{m-1} b _ j e _ {t-j} + 𝒫 _ {t-m}[Y _ t]$ with $\sum _ {j=0}^\infty b _ j^2 = 1 \lt \infty$. (ii) If $\sigma^2 \gt 0$, then $\lbrace e _ {t-j}/\sigma : 0 \le j \le m - 1\rbrace$ is an orthonormal basis of $\bigoplus _ {j=0}^{m-1} \mathop{\mathrm{span}}\nolimits\lbrace e _ {t-j}\rbrace$. Projecting $Y _ t \in ℳ _ t$ onto the orthogonal decomposition $ℳ _ {t-m} \oplus \bigoplus _ {j=0}^{m-1} \mathop{\mathrm{span}}\nolimits\lbrace e _ {t-j}\rbrace$ gives $Y _ t = 𝒫 _ {t-m}[Y _ t] + \sum _ {j=0}^{m-1} b _ j e _ {t-j}$ in $L^2$ ($ℙ$-a.s.), where $b _ j := \frac{𝔼[Y _ t e _ {t-j}]}{\sigma^2} = \frac{𝔼[(Y _ t - \mu)e _ {t-j}]}{\sigma^2}$ is independent of $t$ by covariance stationarity of $(Y _ t, e _ t)$ (as $e _ {t-j} = \lim _ {p \to \infty} e _ {t-j}^{(p)}$ in $L^2$ with time-invariant weights from `Theorem 14.16`) and independent of $m$. At $j = 0$, since $𝒫 _ {t-1}[Y _ t] \in ℳ _ {t-1} \perp e _ t$, $𝔼[Y _ t e _ t] = 𝔼[e _ t^2] = \sigma^2$, giving $b _ 0 = 1$. Finally, since $1 \in ℳ _ {t-m}$, $𝒫 _ {t-m}[Y _ t] - \mu = 𝒫 _ {t-m}[Y _ t - \mu] \in ℳ _ {t-m}$ is orthogonal to $\sum _ {j=0}^{m-1} b _ j e _ {t-j}$, so Pythagoras's theorem gives $\sigma^2 \sum _ {j=0}^{m-1} b _ j^2 + 𝔼[(𝒫 _ {t-m}[Y _ t] - \mu)^2] = 𝔼[(Y _ t - \mu)^2] = \gamma(0)$ for every $m \ge 1$; letting $m \to \infty$ yields Bessel's bound $\sum _ {j=0}^\infty b _ j^2 \le \gamma(0)/\sigma^2 \lt \infty$.

**Note.** Section 14.47 gives a proof sketch deriving the projection coefficients and square-summability via Bessel's inequality and cites Theorem 5.7.1 of Brockwell and Davis (1991) for (14.22). Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 607-623; proof lines 2524-2538; manuscript p. 462.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Wold.lean#L23-L59)

---

### Definition (14.16 deterministic component and non-deterministic process)

**Depends on:** Definition 14.1, Definition (14.14 linear projection onto infinite past history)

**Statement.**
The Wold decomposition shows that $Y _ {t}$ can be written as a linear function of the white noise projection errors plus $\mu _ {t}$. The infinite sum in (14.20) is also known as a **linear process**. The Wold decomposition is a foundational result for linear time series analysis. Since any covariance stationary process can be written in this format this justifies linear models as approximations.

The series $\mu _ {t}$ is the projection of $Y _ {t}$ on the history from the infinite past. It is the part of $Y _ {t}$ which is perfectly predictable from its past values and is called the **deterministic component**. In most cases $\mu _ {t}=\mu$, the unconditional mean of $Y _ {t}$.

In practical applied time series analysis, deterministic components are typically excluded by assumption. We call a stationary time series **non-deterministic** ${ }^{4}$ if $\mu _ {t}=\mu$, a constant. In this case the Wold decomposition has a simpler form.

**Referenced equations:**

$$
    Y _ {t}=\mu _ {t}+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j} \qquad (14.20)
$$

$$
    \mu _ {t}=\lim _ {m \rightarrow \infty} 𝒫 _ {t-m}\left[Y _ {t}\right] . \qquad (14.22)
$$

**Note (addendum).** Mathematical completion: In the Hilbert space $L^2(\Omega, ℱ, ℙ)$, the nested decreasing sequence of closed past subspaces $ℳ _ {t-1} \supseteq ℳ _ {t-2} \supseteq \cdots$ has closed remote-past intersection $ℳ _ {-\infty} := \bigcap _ {m=1}^\infty ℳ _ {t-m}$ (which is independent of $t$ because $\bigcap _ {m=1}^\infty ℳ _ {t-m} = \bigcap _ {s \in ℤ} ℳ _ s$). Because $𝒫 _ {t-m}$ are orthogonal projections onto decreasing closed subspaces $ℳ _ {t-m}$, for $n \gt m$ we have $𝒫 _ {t-m}[Y _ t] - 𝒫 _ {t-n}[Y _ t] \perp ℳ _ {t-n}$ and hence $\Vert 𝒫 _ {t-m}[Y _ t] - 𝒫 _ {t-n}[Y _ t]\Vert _ {L^2}^2 = \Vert 𝒫 _ {t-m}[Y _ t]\Vert _ {L^2}^2 - \Vert 𝒫 _ {t-n}[Y _ t]\Vert _ {L^2}^2 \to 0$ as $m, n \to \infty$ (since $m \mapsto \Vert 𝒫 _ {t-m}[Y _ t]\Vert _ {L^2}^2 \ge 0$ is non-increasing and bounded below by ${0}$), proving that $\mu _ t = \lim _ {m \to \infty} 𝒫 _ {t-m}[Y _ t]$ exists in $L^2(\Omega, ℱ, ℙ)$ and equals the orthogonal projection $𝒫 _ {ℳ _ {-\infty}}[Y _ t]$ (Brockwell and Davis (1991, Theorem 5.7.1)). Since $1 \in ℳ _ {t-m}$ for every $m$, $\mathop{\mathrm{span}}\nolimits\lbrace1\rbrace \subseteq ℳ _ {-\infty}$ and $𝔼[\mu _ t] = 𝔼[Y _ t] = \mu$; thus $(Y _ t)$ is *purely non-deterministic* ($\mu _ t = \mu$ $ℙ$-a.s.) iff $ℳ _ {-\infty} = \mathop{\mathrm{span}}\nolimits\lbrace1\rbrace$ (by Szegő-Kolmogorov's theorem, Brockwell and Davis (1991, Theorem 5.8.1), when $Y _ t$ has spectral density $f(\lambda)$ with no singular spectral measure, $\sigma^2 = 2\pi \exp(\frac{1}{2\pi}\int _ {-\pi}^\pi \log f(\lambda)\thinspace d\lambda)$, and $Y _ t$ is purely non-deterministic iff its spectral measure is absolutely continuous with $\int _ {-\pi}^\pi \log f(\lambda)\thinspace d\lambda \gt -\infty$).

**Note.** Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 625-627, 639-639; manuscript p. 462.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Theorem 14.18

**Depends on:** Definition 14.1, Definition 14.6, Definition (14.14 linear projection onto infinite past history), Definition (14.16 deterministic component and non-deterministic process), Theorem 14.17

**Regime.** covariance stationary non-deterministic scalar Y_t (with mu_t = mu)

**Delivers.** constant-mean Wold linear representation Y_t = mu + sum\_{j=0}^infty b_j e\_{t-j} with square-summable weights (14.21)

**Statement.**
**Theorem 14.18** If $Y _ {t}$ is covariance stationary and non-deterministic then $Y _ {t}$ has the linear representation

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j},
$$

where $b _ {j}$ satisfy (14.21) and $e _ {t}$ are the white noise projection errors (14.18).

**Referenced equations:**

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

$$
    \sum _ {j=1}^{\infty} b _ {j}^{2}\lt\infty, \qquad (14.21)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.18): Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$) on $(\Omega, ℱ, ℙ)$. We prove existence, convergence, orthogonality, covariance stationarity of $\mu _ t$, and uniqueness of Wold's Decomposition (Wold (1938), Brockwell and Davis (1991, Theorem 5.7.1)): (1) $L^2$ *convergence of the infinite MA sum*: By `Theorem 14.16` and `Theorem 14.17`, $e _ t = Y _ t - 𝒫 _ {t-1}[Y _ t] \sim \mathrm{WN}(0, \sigma^2)$ and $\sum _ {j=0}^\infty b _ j^2 \lt \infty$ with $b _ 0 = 1$. For $N \gt M \ge 0$, pairwise orthogonality of $(e _ s) _ {s \in ℤ}$ gives $\big\Vert\sum _ {j=M+1}^N b _ j e _ {t-j}\big\Vert _ {L^2}^2 = \sigma^2 \sum _ {j=M+1}^N b _ j^2 \to 0$ as $M, N \to \infty$, so by completeness of $L^2(\Omega, ℱ, ℙ)$ the partial sums $S _ {t,m} := \sum _ {j=0}^{m-1} b _ j e _ {t-j}$ converge in $L^2$ to $U _ t := \sum _ {j=0}^\infty b _ j e _ {t-j} \in L^2$. (2) *Decomposition* $Y _ t = \mu _ t + U _ t$: Rearranging the finite decomposition $Y _ t = 𝒫 _ {t-m}[Y _ t] + S _ {t,m}$ from the completion of `Theorem 14.17` gives $𝒫 _ {t-m}[Y _ t] = Y _ t - S _ {t,m}$; taking $L^2$ limits as $m \to \infty$ shows both that $\mu _ t := \lim _ {m \to \infty} 𝒫 _ {t-m}[Y _ t] = 𝒫 _ {ℳ _ {-\infty}}[Y _ t]$ exists in $L^2$ (`Definition (14.16 deterministic component and non-deterministic process)`) and that $Y _ t = \mu _ t + \sum _ {j=0}^\infty b _ j e _ {t-j}$ in $L^2$ (hence $ℙ$-a.s. for any chosen representative). (3) *Full two-sided orthogonality* $\mathop{\mathrm{cov}}\nolimits(\mu _ t, e _ s) = 0$ *for all* $t, s \in ℤ$: For every $t, s \in ℤ$, choose $m \ge 1$ large enough that $t - m \le s - 1$; because $\mu _ t \in ℳ _ {-\infty} \subseteq ℳ _ {t-m} \subseteq ℳ _ {s-1}$ while $e _ s \perp ℳ _ {s-1}$, we have $𝔼[\mu _ t e _ s] = 0$ for ALL $t, s \in ℤ$ (not only past $s \le t$, also future $s \gt t$!). Furthermore, since $\mu _ t = Y _ t - U _ t$ where $(Y _ t, e _ t)$ has shift-invariant second moments and $U _ t \perp \mu _ s$ for all $t, s \in ℤ$, we obtain $𝔼[\mu _ t] = 𝔼[Y _ t] - 0 = \mu$ and $\mathop{\mathrm{cov}}\nolimits(\mu _ t, \mu _ {t-k}) = \gamma _ Y(k) - \sigma^2 \sum _ {j=0}^\infty b _ {j+\vert k\vert}b _ j$ independent of $t$, so $(\mu _ t) _ {t \in ℤ}$ is covariance stationary with $𝒫 _ {t-1}[\mu _ t] = \mu _ t$ (since $\mu _ t \in ℳ _ {-\infty} \subseteq ℳ _ {t-1}$). (4) *Uniqueness*: If $Y _ t = \widetilde{\mu} _ t + \sum _ {j=0}^\infty \widetilde{b} _ j \widetilde{e} _ {t-j}$ is any decomposition with $\widetilde{e} _ t \sim \mathrm{WN}(0, \widetilde{\sigma}^2)$, $\widetilde{b} _ 0 = 1$, $\sum _ {j=0}^\infty \widetilde{b} _ j^2 \lt \infty$, $\widetilde{\mu} _ t \in ℳ _ {-\infty}$, $\widetilde{e} _ t \in ℳ _ t$, and $\widetilde{\mu} _ t \perp \widetilde{e} _ s$ for all $t, s$ (with $\overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1, \widetilde{\mu} _ s : s \le t\rbrace \cup \lbrace\widetilde{e} _ s : s \le t\rbrace) = ℳ _ t$), then $\widetilde{e} _ t \perp ℳ _ {t-1}$ forces $𝒫 _ {t-1}[Y _ t] = Y _ t - \widetilde{e} _ t$, so $\widetilde{e} _ t = e _ t$ $ℙ$-a.s., $\widetilde{\sigma}^2 = \sigma^2$, and if $\sigma^2 \gt 0$, $\widetilde{b} _ j = 𝔼[Y _ t e _ {t-j}]/\sigma^2 = b _ j$ and $\widetilde{\mu} _ t = Y _ t - \sum _ {j=0}^\infty b _ j e _ {t-j} = \mu _ t$ $ℙ$-a.s.

**Note.** Immediate specialization of Theorem 14.17 when the deterministic component satisfies mu_t = mu (with b_0 = 1 when sigma^2 > 0). Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 641-647; manuscript p. 462.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Wold, Herman (1938): *A Study in the Analysis of Stationary Time Series*, Almqvist & Wiksell. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Wold.lean#L62-L109)

---

### Definition 14.7

**Depends on:** none

**Statement.**
**Definition 14.7** The **lag operator** L satisfies $\mathrm{L} Y _ {t}=Y _ {t-1}$.

**Note (addendum).** Mathematical completion: For a covariance-stationary process $(Y _ t) _ {t \in ℤ}$ on $(\Omega, ℱ, ℙ)$, the lag (backshift) operator $\mathrm{L}$ is rigorously defined on the closed time-domain Hilbert space $ℳ _ \infty := \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ t : t \in ℤ\rbrace)$ by setting $\mathrm{L}(1) := 1$ and $\mathrm{L}(Y _ t) := Y _ {t-1}$ for all $t \in ℤ$; because $\Vert\sum _ {i=1}^k c _ i(Y _ {t _ i - 1} - \mu)\Vert _ {L^2}^2 = \sum _ {i,j=1}^k c _ i c _ j \gamma(t _ i - t _ j) = \Vert\sum _ {i=1}^k c _ i(Y _ {t _ i} - \mu)\Vert _ {L^2}^2$, $\mathrm{L}$ extends uniquely by linearity and continuity to a unitary operator on the centered space $\widetilde{ℳ} _ \infty := \lbrace Z \in ℳ _ \infty : 𝔼[Z] = 0\rbrace$ ($\Vert\mathrm{L}Z\Vert _ {L^2} = \Vert Z\Vert _ {L^2}$; Brockwell and Davis (1991, Section 4.10)). Note a crucial algebraic subtlety with constants: $\mathrm{L}c = c$ for constant $c \in ℝ$, so $b(\mathrm{L})(c + Z _ t) = b(1)c + b(\mathrm{L})Z _ t$! For an infinite series $b(\mathrm{L}) = \sum _ {k=0}^\infty b _ k \mathrm{L}^k$, operator convergence $b(\mathrm{L})Z _ t = \lim _ {N \to \infty} \sum _ {k=0}^N b _ k Z _ {t-k}$ in $L^2$ holds for EVERY covariance-stationary $Z _ t$ whenever $\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$ (since $\sum _ {k=0}^\infty \vert b _ k\vert\Vert Z _ {t-k}\Vert _ {L^2} = \Vert Z _ 0\Vert _ {L^2}\sum _ {k=0}^\infty \vert b _ k\vert \lt \infty$), and holds for weak white noise $Z _ t = e _ t \sim \mathrm{WN}(0, \sigma^2)$ under the weaker condition $\sum _ {k=0}^\infty b _ k^2 \lt \infty$.

**Note.** Higher powers satisfy L^k Y_t = Y\_{t-k}, allowing linear representations to be written compactly via lag polynomials b(L) = sum\_{j=0}^infty b_j L^j. Section 14.17 Lag Operator. Source passage: Ch_14/Ch_14.md, lines 658-658; manuscript p. 463.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

[Previous part](part_03.md) · [Next part](part_05.md)
