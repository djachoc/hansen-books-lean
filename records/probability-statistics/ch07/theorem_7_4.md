[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.4

**Depends on:** Result (7.3 upper-tail criterion for convergence in probability), Theorem 7.3, Theorem 2.10, Theorem 2.9

**Regime.** i.i.d. observations with a finite first absolute moment.

**Delivers.** Convergence in probability of the sample mean to the population expectation.

**Statement.**
**Theorem 7.4 Weak Law of Large Numbers (WLLN)**. If $X _ {i}$ are independent and identically distributed and $𝔼\vert X\vert\lt\infty$, then as $n \rightarrow \infty$

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \underset{p}{\longrightarrow} 𝔼[X] .
$$

**Proof.**
Without loss of generality we can assume $𝔼[X]=0$. We need to show that for all ${\delta\gt0}$ and ${\eta\gt0}$ there is some $N\lt\infty$ so that for all $n \geq N, ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\delta\right] \leq \eta$. Fix $\delta$ and $\eta$. Set $\epsilon=\delta \eta / 3$. Pick $C\lt\infty$ large enough so that

$$
    𝔼[\vert X\vert \mathbb{1}\lbrace\vert X\vert\gt C\rbrace] \leq \epsilon \qquad (7.5)
$$

which is possible since $𝔼\vert X\vert\lt\infty$. Define the random variables

$$
    \begin{aligned}
    W _ {i} & =X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert \leq C\rbrace] \cr
    Z _ {i} & =X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert\gt C\right\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace]
    \end{aligned}
$$

so that

$$
    \bar{X} _ {n}=\bar{W} _ {n}+\bar{Z} _ {n}
$$

and

$$
    𝔼\left\vert\bar{X} _ {n}\right\vert \leq 𝔼\left\vert\bar{W} _ {n}\right\vert+𝔼\left\vert\bar{Z} _ {n}\right\vert . \qquad (7.6)
$$

We now show that sum of the expectations on the right-hand-side can be bounded below ${3 \epsilon}$.

First, by the triangle inequality and the expectation inequality (Theorem 2.10),

$$
    \begin{aligned}
    𝔼\vert Z\vert & =𝔼\vert X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace]\vert \cr
    & \leq 𝔼\vert X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace\vert+\vert 𝔼[X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace]\vert \cr
    & \leq 2 𝔼\vert X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace\vert \cr
    & \leq 2 \epsilon, \qquad (7.7)
    \end{aligned}
$$

and thus by the triangle inequality and (7.7)

$$
    𝔼\left\vert\bar{Z} _ {n}\right\vert=𝔼\left\vert\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\right\vert \leq \frac{1}{n} \sum _ {i=1}^{n} 𝔼\left\vert Z _ {i}\right\vert \leq 2 \epsilon . \qquad (7.8)
$$

Second, by a similar argument

$$
    \begin{aligned}
    \left\vert W _ {i}\right\vert & =\left\vert X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert \leq C\rbrace]\right\vert \cr
    & \leq\left\vert X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace\right\vert+\vert 𝔼[X \mathbb{1}\lbrace\vert X\vert \leq C\rbrace]\vert \cr
    & \leq 2\left\vert X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace\right\vert \cr
    & \leq 2 C \qquad (7.9)
    \end{aligned}
$$

where the final inequality is (7.5). Then by Jensen's inequality (Theorem 2.9), the fact that the $W _ {i}$ are i.i.d. and mean zero, and (7.9),

$$
    \left(𝔼\left\vert\bar{W} _ {n}\right\vert\right)^{2} \leq 𝔼\left[\left\vert\bar{W} _ {n}\right\vert^{2}\right]=\frac{𝔼\left[W^{2}\right]}{n} \leq \frac{4 C^{2}}{n} \leq \epsilon^{2} \qquad (7.10)
$$

the final inequality holding for $n \geq 4 C^{2} / \epsilon^{2}=36 C^{2} / \delta^{2} \eta^{2}$. Equations (7.6), (7.8) and (7.10) together show that

$$
    𝔼\left\vert\bar{X} _ {n}\right\vert \leq 3 \epsilon \qquad (7.11)
$$

as desired.

Finally, by Markov's inequality (Theorem 7.3) and (7.11),

$$
    ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\delta\right] \leq \frac{𝔼\left\vert\bar{X} _ {n}\right\vert}{\delta} \leq \frac{3 \epsilon}{\delta}=\eta,
$$

the final equality by the definition of $\epsilon$. We have shown that for any ${\delta\gt0}$ and ${\eta\gt0}$ then for all $n \geq$ $36 C^{2} / \delta^{2} \eta^{2}, ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\delta\right] \leq \eta$, as needed.

**Note (printed slip).** After (7.9) the proof says “where the final inequality is (7.5)”. The last step of (7.9), the bound by 2C, follows from the truncation at C; (7.5) is the choice of C used for the last step of (7.7).

**Note (addendum).** The third line of (7.9) bounds &#124;W_i&#124; by 2&#124;X_i 1{&#124;X_i&#124; ≤ C}&#124;. That intermediate step does not hold in general (the expectation term is not bounded by the realised value); the conclusion &#124;W_i&#124; ≤ 2C does, because each of the two terms in the line above is at most C.

**Note (addendum).** Mathematical completion: Here $(X _ {i}) _ {i \ge 1}$ are i.i.d. real random variables with generic copy $X \stackrel{d}{=} X _ {1}$ satisfying $𝔼\vert X\vert \lt \infty$ (companion `hansen_2022_econometrics :: Theorem 6.1`, `hansen_2022_econometrics :: Theorem 6.2`, and stationary ergodic extension `hansen_2022_econometrics :: Theorem 14.9`). Four details complete the printed $L^{1}$-truncation proof (which requires only *pairwise* independence with identical distribution and actually establishes $L^{1}$ convergence $𝔼\vert\bar{X} _ {n} - 𝔼[X]\vert \to 0$ in (7.11), whence $\bar{X} _ {n} \xrightarrow{p} 𝔼[X]$ by `Theorem 7.3` and Bass (2024, Proposition 10.5)): (1) setting $\mu = 𝔼[X] \in ℝ$ and $\widetilde{X} _ {i} = X _ {i} - \mu$ reduces to $𝔼[\widetilde{X} _ {1}] = 0$ because $(\widetilde{X} _ {i}) _ {i \ge 1}$ are i.i.d. with $𝔼\vert\widetilde{X} _ {1}\vert \le 𝔼\vert X\vert + \vert\mu\vert \lt \infty$ and $n^{-1}\sum _ {i=1}^{n} \widetilde{X} _ {i} = \bar{X} _ {n} - \mu$; (2) existence of $C \lt \infty$ in (7.5) follows from the Dominated Convergence Theorem (`Theorem A.26`), since $\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt m\rbrace \to 0$ pointwise as $m \to \infty$ and $\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt m\rbrace \le \vert X\vert \in L^{1}(ℙ)$; (3) $\bar{X} _ {n} = \bar{W} _ {n} + \bar{Z} _ {n}$ uses $\mathbb{1}\lbrace\vert X _ {i}\vert \le C\rbrace + \mathbb{1}\lbrace\vert X _ {i}\vert \gt C\rbrace = 1$ and $𝔼[X] = 0$, so $W _ {i} + Z _ {i} = X _ {i} - 𝔼[X] = X _ {i}$; and (4) repairing the invalid third line of (7.9) directly via $\vert W _ {i}\vert \le \vert X _ {i}\vert\mathbb{1}\lbrace\vert X _ {i}\vert \le C\rbrace + 𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \le C\rbrace] \le C + C = 2C$, pairwise independence of $W _ {i} = \psi(X _ {i})$ gives $𝔼[\bar{W} _ {n}^{2}] = n^{-1}𝔼[W _ {1}^{2}] \le 4C^{2}/n$ (indeed $\mathop{\mathrm{var}}\nolimits[W _ {1}] = \mathop{\mathrm{var}}\nolimits[X\mathbb{1}\lbrace\vert X\vert \le C\rbrace] \le C^{2}$) and $𝔼\vert\bar{W} _ {n}\vert \le (𝔼[\bar{W} _ {n}^{2}])^{1/2} \le \epsilon$ in (7.10), with $\lbrace\vert\bar{X} _ {n}\vert \gt \delta\rbrace \subseteq \lbrace\vert\bar{X} _ {n}\vert \ge \delta\rbrace$ in `Theorem 7.3`. *Alternative characteristic-function proof without finite variance* (van der Vaart (1998, Proposition 2.16); Bass (2024, Proposition 21.43)): under mutual independence, set $Y _ {i} = X _ {i} - \mu$ ($𝔼\vert Y _ {1}\vert \lt \infty$, $𝔼[Y _ {1}] = 0$). Using $\vert e^{iu} - 1 - iu\vert = \vert\int _ {0}^{u}(e^{is} - 1)\thinspace ds\vert \le \min(2\vert u\vert, u^{2}/2)$ ($u \in ℝ$), $\varphi _ {Y}(s) = 𝔼[e^{isY _ {1}}]$ satisfies $\vert\varphi _ {Y}(s) - 1\vert = \vert 𝔼[e^{isY _ {1}} - 1 - isY _ {1}]\vert \le \vert s\vert\thinspace 𝔼[\vert Y _ {1}\vert\min(2, \vert s\vert\thinspace\vert Y _ {1}\vert/2)] = o(\vert s\vert)$ as $s \to 0$ by `Theorem A.26`. For each $t \in ℝ$, $a _ {n} := \varphi _ {Y}(t/n) = 1 + o(n^{-1})$ satisfies $\vert a _ {n}\vert \le 1$, so $\vert\varphi _ {\bar{X} _ {n} - \mu}(t) - 1\vert = \vert a _ {n}^{n} - 1\vert \le n\vert a _ {n} - 1\vert \to 0$; Lévy's continuity theorem (van der Vaart (1998, Theorem 2.13); `Theorem 8.1`) gives $\bar{X} _ {n} - \mu \xrightarrow{d} 0$, and `Result (8.2 convergence to a constant)` (van der Vaart (1998, Theorem 2.7)) yields $\bar{X} _ {n} \xrightarrow{p} \mu$.

**Note.** Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 147-151; proof lines 453-530; manuscript p. 153.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L367-L388). Also: [`theorem_7_4_pairwise`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L390-L410), [`theorem_7_4_L1`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L412-L440)
