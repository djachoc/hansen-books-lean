[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.13

**Depends on:** Definition (14.9 information set and conditional expectation), Definition (14.12 strong mixing and beta-mixing), Result (Triangle Inequality B.1), Result (Hölder's Inequality B.31), Result (Conditional Jensen's Inequality B.28)

**Regime.** strong mixing pair (X_t, Z_t) with mixing coefficients alpha(ell); (1) bounded &#124;X_t&#124; <= C_1, &#124;Z_t&#124; <= C_2, (2) E&#124;X_t&#124;^r < infty and E&#124;Z_t&#124;^q < infty with 1/r + 1/q < 1, (3) E[Z_t] = 0 and E&#124;Z_t&#124;^r < infty for r >= 1

**Delivers.** mixing covariance inequalities (parts 1-2) and L^1 conditional-expectation decay bound (part 3)

**Statement.**
**Theorem 14.13** Let $ℱ _ {-\infty}^{t}$ and $ℱ _ {t}^{\infty}$ be constructed from the pair ( $X _ {t}, Z _ {t}$ ).

1. If $\left\vert X _ {t}\right\vert \leq C _ {1}$ and $\left\vert Z _ {t}\right\vert \leq C _ {2}$ then

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 4 C _ {1} C _ {2} \alpha(\ell) .
$$

2. If $𝔼\left\vert X _ {t}\right\vert^{r}\lt\infty$ and $𝔼\left\vert Z _ {t}\right\vert^{q}\lt\infty$ for $1 / r+1 / q\lt1$ then

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 8\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / r-1 / q} .
$$

3. If $𝔼\left[Z _ {t}\right]=0$ and $𝔼\left\vert Z _ {t}\right\vert^{r}\lt\infty$ for $r \geq 1$ then

$$
    𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right\vert \leq 6\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} .
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}\left(𝔼\Vert Y\Vert^{q}\right)^{1 / q} . \qquad (\text{B.31})
$$

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

**Proof.**
**Proof of Theorem 14.13.1** Without loss of generality suppose $𝔼\left[X _ {t}\right]=0$ and $𝔼\left[Z _ {t}\right]=0$. Set $\eta _ {t-m}=$ $\mathop{\mathrm{sgn}}\nolimits\left(𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right)$. By iterated expectations, $\left\vert X _ {t}\right\vert \leq C _ {1},\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right\vert=\eta _ {t-m} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]$, and again using iterated expectations

$$
    \begin{aligned}
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-m}, Z _ {t}\right)\right\vert & =\left\vert 𝔼\left[𝔼\left[X _ {t-m} Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right]\right\vert \cr
    & =\left\vert 𝔼\left(X _ {t-m} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right)\right\vert \cr
    & \leq C _ {1} 𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right\vert \cr
    & =C _ {1} 𝔼\left[\eta _ {t-m} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right] \cr
    & =C _ {1} 𝔼\left[𝔼\left[\eta _ {t-m} Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right] \cr
    & =C _ {1} 𝔼\left[\eta _ {t-m} Z _ {t}\right] \cr
    & =C _ {1} \mathop{\mathrm{cov}}\nolimits\left(\eta _ {t-m}, Z _ {t}\right) . \qquad (14.72)
    \end{aligned}
$$

Setting $\xi _ {t}=\mathop{\mathrm{sgn}}\nolimits\left(𝔼\left[X _ {t-m} \mid ℱ _ {t}^{\infty}\right]\right)$, by a similar argument (14.72) is bounded by $C _ {1} C _ {2} \mathop{\mathrm{cov}}\nolimits\left(\eta _ {t-m}, \xi _ {t}\right)$. Set $A _ {1}=\mathbb{1}\left\lbrace\eta _ {t-m}=1\right\rbrace, A _ {2}=\mathbb{1}\left\lbrace\eta _ {t-m}=-1\right\rbrace, B _ {1}=\mathbb{1}\left\lbrace\xi _ {t}=1\right\rbrace, B _ {2}=\mathbb{1}\left\lbrace\xi _ {t}=-1\right\rbrace$. We calculate

$$
    \begin{aligned}
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(\eta _ {t-m}, \xi _ {t}\right)\right\vert & =\mid ℙ\left[A _ {1} \cap B _ {1}\right]+ℙ\left[A _ {2} \cap B _ {2}\right]-ℙ\left[A _ {2} \cap B _ {1}\right]-ℙ\left[A _ {1} \cap B _ {2}\right] \cr
    & -ℙ\left[A _ {1}\right] ℙ\left[B _ {1}\right]-ℙ\left[A _ {2}\right] ℙ\left[B _ {2}\right]+ℙ\left[A _ {2}\right] ℙ\left[B _ {1}\right]+ℙ\left[A _ {1}\right] ℙ\left[B _ {2}\right] \mid \cr
    & \leq 4 \alpha(m) .
    \end{aligned}
$$

Together, $\left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-m}, z _ {t}\right)\right\vert \leq 4 C _ {1} C _ {2} \alpha(m)$ as claimed. $\square$

**Proof of Theorem 14.13.2** Assume $𝔼\left[X _ {t}\right]=0$ and $𝔼\left[Z _ {t}\right]=0$. We first show that if $\left\vert X _ {t}\right\vert \leq C$ then

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 6 C\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} . \qquad (14.73)
$$

Indeed, if $\alpha(\ell)=0$ the result is immediate so assume $\alpha(\ell)\gt0$. Set $D=\alpha(\ell)^{-1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r}, V _ {t}=Z _ {t} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert \leq D\right\rbrace$ and $W _ {t}=Z _ {t} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert\gt D\right\rbrace$. Using the triangle inequality (B.1) and then part 1, because $\left\vert X _ {t}\right\vert \leq C$ and $\left\vert V _ {t}\right\vert \leq D$,

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq\left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, V _ {t}\right)\right\vert+\left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, W _ {t}\right)\right\vert \leq 4 C D \alpha(\ell)+2 C 𝔼\left\vert w _ {t}\right\vert .
$$

Also,

$$
    𝔼\left\vert W _ {t}\right\vert=𝔼\left\vert Z _ {t} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert\gt D\right\rbrace\right\vert=𝔼\left\vert\frac{\left\vert Z _ {t}\right\vert^{r}}{\left\vert Z _ {t}\right\vert^{r-1}} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert\gt D\right\rbrace\right\vert \leq \frac{𝔼\left\vert Z _ {t}\right\vert^{r}}{D^{r-1}}=\alpha(\ell)^{(r-1) / r}\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r}
$$

using the definition of $D$. Together we have

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 6 C\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} .
$$

which is (14.73) as claimed.

Now set $C=\alpha(\ell)^{-1 / r}\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}, V _ {t}=X _ {t} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert \leq C\right\rbrace$ and $W _ {t}=X _ {t} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert\gt C\right\rbrace$. Using the triangle inequality and (14.73)

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq\left\vert\mathop{\mathrm{cov}}\nolimits\left(V _ {t-\ell}, Z _ {t}\right)\right\vert+\left\vert\mathop{\mathrm{cov}}\nolimits\left(W _ {t-\ell}, Z _ {t}\right)\right\vert .
$$

Since $\left\vert V _ {t}\right\vert \leq C$, using (14.73) and the definition of $C$

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(V _ {t-\ell}, Z _ {t}\right)\right\vert \leq 6 C\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / q}=6\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / q-1 / r} .
$$

Using Hölder's inequality (B.31) and the definition of $C$

$$
    \begin{aligned}
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(W _ {t-\ell}, Z _ {t}\right)\right\vert & \leq 2\left(𝔼\left\vert W _ {t}\right\vert^{q /(q-1)}\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & =2\left(𝔼\left[\left\vert X _ {t}\right\vert^{q /(q-1)} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert\gt C\right\rbrace\right]\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & =2\left(𝔼\left[\frac{\left\vert X _ {t}\right\vert^{r}}{\left\vert X _ {t}\right\vert^{r-q /(q-1)}} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert\gt C\right\rbrace\right]\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & \leq \frac{2}{C^{r(q-1) / q-1}}\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & =2\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / q-1 / r} .
    \end{aligned}
$$

Together we have

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 8\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / r-1 / q}
$$

as claimed. $\square$

**Proof of Theorem 14.13.3** Set $\eta _ {t-\ell}=\mathop{\mathrm{sgn}}\nolimits\left(𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right)$ which satisfies $\left\vert\eta _ {t-\ell}\right\vert \leq 1$. Since $\eta _ {t-\ell}$ is $ℱ _ {-\infty}^{t-\ell}$ - measurable, iterated expectations, using (14.73) with $C=1$, the conditional Jensen's inequality (B.28), and iterated expectations,

$$
    \begin{aligned}
    𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right\vert & =𝔼\left[\eta _ {t-\ell} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right] \cr
    & =𝔼\left[𝔼\left[\eta _ {t-\ell} Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right] \cr
    & =𝔼\left[\eta _ {t-\ell} Z _ {t}\right] \cr
    & \leq 6\left(𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} \cr
    & \leq 6\left(𝔼\left(𝔼\left[\left\vert Z _ {t}\right\vert^{r} \mid ℱ _ {-\infty}^{t-\ell}\right]\right)\right)^{1 / r} \alpha(\ell)^{1-1 / r} \cr
    & =6\left(𝔼\left\vert Z _ {t}\right\vert^{r} \mid\right)^{1 / r} \alpha(\ell)^{1-1 / r}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** In the proof of part 1, the final sentence prints lowercase $z _ {t}$ in $\vert\mathop{\mathrm{cov}}\nolimits(X _ {t-m}, z _ {t})\vert \leq 4 C _ {1} C _ {2} \alpha(m)$; read $Z _ {t}$.

**Note (printed slip).** In the proof of part 2, the covariance split prints lowercase $w _ {t}$ in $2C𝔼\vert w _ {t}\vert$ (read $W _ {t}$), and the display concluding (14.73) prints $(𝔼\vert X _ {t}\vert^{r})^{1/r}$ where $(𝔼\vert Z _ {t}\vert^{r})^{1/r}$ is meant.

**Note (printed slip).** In the proof of part 3, the final line of the aligned display prints a stray bar in $6(𝔼\vert Z _ {t}\vert^{r} \mid)^{1/r}$; read $6(𝔼\vert Z _ {t}\vert^{r})^{1/r}$.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.13): These covariance and $\text{conditional-}L^p$ mixing inequalities are due to Ibragimov (1962, Lemma 1.2), Davydov (1968, Lemma 2.1), and McLeish (1975) (see Davidson (1994, Theorem 14.2) and Davidson (1994, Corollary 14.3)). Two subtle defects in the printed proof on pp. 500–502 must be repaired for Lean 4 formalization: (1) *Proving the exact constants* ${4}$, ${6}$*, and* ${8}$ *without the invalid WLOG centering step*: On p. 500 the printed proof opens with "Without loss of generality, assume $𝔼[X _ t] = 𝔼[Z _ t] = 0$", even though the hypotheses $\vert X _ t\vert \le C _ 1$, $\vert Z _ t\vert \le C _ 2$, and $\Vert X _ t\Vert _ p, \Vert Z _ t\Vert _ q$ in the conclusions are *uncentered*—naively replacing $X _ t, Z _ t$ by $X _ t - 𝔼[X _ t]$ and $Z _ t - 𝔼[Z _ t]$ can double $\vert X _ t - 𝔼[X _ t]\vert \le 2C _ 1$ and $\Vert X _ t - 𝔼[X _ t]\Vert _ p \le 2\Vert X _ t\Vert _ p$, which would inflate ${4}$ to ${16}$ and ${8}$ to ${32}$. Keeping $X _ {t-\ell}$ and $Z _ t$ uncentered preserves every printed constant cleanly: (i) For `Theorem 14.13`(1) ($\vert X _ {t-\ell}\vert \le C _ 1$, $\vert Z _ t\vert \le C _ 2$), set $\Delta := 𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}] - 𝔼[Z _ t]$ and $A^+ := \lbrace\Delta \ge 0\rbrace \in ℱ _ {-\infty}^{t-\ell}$. Since $𝔼[\Delta] = 0$, we have $𝔼\vert\Delta\vert = 𝔼[\Delta\mathbb{1} _ {A^+}] - 𝔼[\Delta\mathbb{1} _ {(A^+)^c}] = 2𝔼[\Delta\mathbb{1} _ {A^+}] = 2(𝔼[Z _ t\mathbb{1} _ {A^+}] - 𝔼[Z _ t]ℙ(A^+))$. Shifting $W _ t := Z _ t + C _ 2 \in [0, 2C _ 2]$ leaves the covariance unchanged and yields by Tonelli's layer-cake representation $W _ t = \int _ 0^{2C _ 2} \mathbb{1} _ {\lbrace W _ t \gt u\rbrace}\thinspace du$ that $𝔼[Z _ t\mathbb{1} _ {A^+}] - 𝔼[Z _ t]ℙ(A^+) = \int _ 0^{2C _ 2} [ℙ(\lbrace W _ t \gt u\rbrace \cap A^+) - ℙ(W _ t \gt u)ℙ(A^+)]\thinspace du \le 2C _ 2\alpha(\ell)$ (since $\lbrace W _ t \gt u\rbrace \in ℱ _ t^\infty$), whence $𝔼\vert\Delta\vert \le 4C _ 2\alpha(\ell)$ and $\vert\mathop{\mathrm{cov}}\nolimits(X _ {t-\ell}, Z _ t)\vert = \vert 𝔼[X _ {t-\ell}\Delta]\vert \le C _ 1𝔼\vert\Delta\vert \le 4C _ 1 C _ 2\alpha(\ell)$. (ii) For (14.73) ($\vert X _ 1\vert \le C$, $Z _ t \in L^q$ with $1 \le q \lt \infty$; if $\alpha(\ell) = 0$ then $ℱ _ {-\infty}^{t-\ell}$ and $ℱ _ t^\infty$ are independent so $\mathop{\mathrm{cov}}\nolimits = 0$, hence assume $\alpha(\ell) \gt 0$), split $Z _ t = Z _ {t,D} + \widetilde{Z} _ {t,D}$ with $Z _ {t,D} := Z _ t\mathbb{1}\lbrace\vert Z _ t\vert \le D\rbrace$, $\widetilde{Z} _ {t,D} := Z _ t\mathbb{1}\lbrace\vert Z _ t\vert \gt D\rbrace$, and $D := \Vert Z _ t\Vert _ q \alpha(\ell)^{-1/q}$. Part 1 gives $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, Z _ {t,D})\vert \le 4CD\alpha(\ell) = 4C\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/q}$, while $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, \widetilde{Z} _ {t,D})\vert \le 𝔼[\vert X _ 1\vert\vert\widetilde{Z} _ {t,D}\vert] + 𝔼\vert X _ 1\vert\thinspace 𝔼\vert\widetilde{Z} _ {t,D}\vert \le 2C𝔼\vert\widetilde{Z} _ {t,D}\vert \le 2CD^{1-q}𝔼\vert Z _ t\vert^q = 2C\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/q}$, summing to $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, Z _ t)\vert \le 6C\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/q}$. (iii) For `Theorem 14.13`(2) ($1/p + 1/q \lt 1$, with $p = \infty$ or $q = \infty$ already covered by (14.73)), split $X _ {t-\ell} = X _ 1 + X _ 2$ at $C := \Vert X _ {t-\ell}\Vert _ p \alpha(\ell)^{-1/p}$ ($\alpha(\ell) \gt 0$), and let $s := q/(q - 1) \in (1, p)$. By (14.73), $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, Z _ t)\vert \le 6\Vert X _ {t-\ell}\Vert _ p\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/p-1/q}$; by Hölder's and Lyapunov's inequalities ($1 \le s, q$), $\vert\mathop{\mathrm{cov}}\nolimits(X _ 2, Z _ t)\vert \le 𝔼[\vert X _ 2\vert\vert Z _ t\vert] + 𝔼\vert X _ 2\vert\thinspace 𝔼\vert Z _ t\vert \le 2\Vert X _ 2\Vert _ s\Vert Z _ t\Vert _ q \le 2(C^{s-p}𝔼\vert X _ {t-\ell}\vert^p)^{1/s}\Vert Z _ t\Vert _ q = 2\Vert X _ {t-\ell}\Vert _ p\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/p-1/q}$ (since $p/s - 1 = p(1 - 1/p - 1/q){}$), summing to $8\Vert X _ {t-\ell}\Vert _ p\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/p-1/q}$! (2) *Repair of the line-2447 measurability slip in `Theorem 14.13`(3)*: On p. 502, the printed proof treats $p = 1$: with $\Delta := 𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}] - 𝔼[Z _ t]$ (there $𝔼[Z _ t] = 0$) it sets $\eta _ {t-\ell} := \mathop{\mathrm{sgn}}\nolimits(\Delta)$ (for general $p \ge 1$ below, $\eta _ {t-\ell} := \vert\Delta\vert^{p-1}\mathop{\mathrm{sgn}}\nolimits(\Delta) \in ℱ _ {-\infty}^{t-\ell}$), correctly reduces $𝔼\vert\Delta\vert$ to $𝔼[\eta _ {t-\ell} Z _ t]$, but then bounds this by $6(𝔼\vert\Delta\vert^r)^{1/r}\alpha(\ell)^{1-1/r}$, i.e. applies (14.73) to $(\eta _ {t-\ell}, 𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}])$—which is invalid because $𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}]$ is $ℱ _ {-\infty}^{t-\ell}$-measurable, NOT $ℱ _ t^\infty$-measurable! Instead, apply the tower property first: since $\eta _ {t-\ell}$ is $ℱ _ {-\infty}^{t-\ell}$-measurable, $𝔼\vert\Delta\vert^p = 𝔼[\eta _ {t-\ell}\Delta] = 𝔼[\eta _ {t-\ell}(Z _ t - 𝔼[Z _ t])] = \mathop{\mathrm{cov}}\nolimits(\eta _ {t-\ell}, Z _ t)$, where $Z _ t$ IS $ℱ _ t^\infty$-measurable. When $p = r$, Conditional Jensen's inequality gives $\Vert\Delta\Vert _ r \le 2\Vert Z _ t\Vert _ r \le 8\Vert Z _ t\Vert _ r \alpha(\ell)^0$; when $p = 1 \lt r$, $\vert\eta _ {t-\ell}\vert \le 1$, so (14.73) gives $\Vert\Delta\Vert _ 1 \le 6\Vert Z _ t\Vert _ r \alpha(\ell)^{1-1/r} \le 8\Vert Z _ t\Vert _ r \alpha(\ell)^{1-1/r}$; when $1 \lt p \lt r$, `Theorem 14.13`(2) with exponents $(p/(p - 1), r)$ gives $\Vert\Delta\Vert _ p^p = \mathop{\mathrm{cov}}\nolimits(\eta _ {t-\ell}, Z _ t) \le 8\Vert\eta _ {t-\ell}\Vert _ {p/(p-1)}\Vert Z _ t\Vert _ r \alpha(\ell)^{1-(1-1/p)-1/r} = 8\Vert\Delta\Vert _ p^{p-1}\Vert Z _ t\Vert _ r \alpha(\ell)^{1/p-1/r}$, and dividing by $\Vert\Delta\Vert _ p^{p-1}$ (when $\Vert\Delta\Vert _ p \gt 0$) yields $\Vert\Delta\Vert _ p \le 8\Vert Z _ t\Vert _ r \alpha(\ell)^{1/p-1/r}$.

**Note.** Proved part by part under three headings (Proof of Theorem 14.13.1, Proof of Theorem 14.13.2, and Proof of Theorem 14.13.3) in Section 14.47. Section 14.12 Mixing. Source passage: Ch_14/Ch_14.md, lines 481-494; proof lines 2356-2380, 2382-2438, 2440-2453; manuscript p. 459.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Davydov, Yu. A. (1968): “Convergence of distributions generated by stationary stochastic processes,” *Theory of Probability and Its Applications*, 13, 691-696. · [DOI 10.1137/1113086](https://doi.org/10.1137/1113086) (3) Ibragimov, Ildar A. (1962): “Some limit theorems for stationary processes,” *Theory of Probability and Its Applications*, 7, 349-382. · [DOI 10.1137/1107036](https://doi.org/10.1137/1107036) (4) McLeish, Don L. (1975): “A maximal inequality and dependent strong laws,” *The Annals of Probability*, 3, 829-839. · [DOI 10.1214/aop/1176996269](https://doi.org/10.1214/aop/1176996269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MixingInequalities.lean#L218-L259)
