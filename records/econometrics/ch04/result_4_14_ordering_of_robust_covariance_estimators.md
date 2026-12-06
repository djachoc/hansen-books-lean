[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.14 ordering of robust covariance estimators)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Exercise 4.10

**Regime.** deterministic comparison of the HC0, HC2 and HC3 matrices using the displayed ordering of the leverage weights; no moment condition

**Delivers.** ordering of the HC0, HC2 and HC3 covariance matrix estimates

**Statement.**
Since $\left(1-h _ {i i}\right)^{-2}\gt\left(1-h _ {i i}\right)^{-1}\gt1$ it is straightforward to show that

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}\lt\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2}\lt\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} . \qquad (4.40)
$$

(See Exercise 4.10.) The inequality $𝑨\lt 𝑩$ when applied to matrices means that the matrix $𝑩-𝑨$ is positive definite.

**Proof.** Not proved in source. The book says: "(See Exercise 4.10.)"

**Note (addendum).** Mathematical completion (weak vs strict Loewner ordering and complete proof of (4.40)): Assume $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ so $\mathrm{HC0}$, $\mathrm{HC2}$, and $\mathrm{HC3}$ exist (making the result self-contained without unverified `Exercise 4.10`). Crucially, for general $𝒀 \in ℝ^{n}$ and $𝑿$, what holds **unconditionally for every sample** is the **weak** Loewner positive-semidefinite ordering $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \le \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} \le \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$ (MacKinnon and White (1985)), whereas the printed **strict** positive-definite inequality $\lt$ fails whenever $\mathop{\mathrm{span}}\nolimits\lbrace X _ {i} : h _ {ii} \gt 0 \text{ and } \widehat{e} _ {i} \ne 0\rbrace \subsetneq ℝ^{k}$! *Counterexample to strict* $\lt$: For $n = 4, k = 2$, $X _ {1} = X _ {2} = (1, 1)'$, $X _ {3} = X _ {4} = (0, 1)'$ ($h _ {ii} = 1/2 \in (0, 1)$ for all $i$), and $Y = (5, 5, 1, -1)'$, we have $\widehat{e} = (0, 0, 1, -1)'$, so $(1 - h _ {ii})^{-2} = 4 \gt (1 - h _ {ii})^{-1} = 2 \gt 1$ holds for every $i$, yet $\sum _ {i=1}^{4}[(1 - h _ {ii})^{-1} - 1]X _ {i}X _ {i}'\widehat{e} _ {i}^{2} = \bigl[\substack{0\cr 0}\mkern4mu \substack{0\cr 2}\bigr]$ has rank ${1 \lt 2}$ and is singular (not positive definite; likewise $X _ {i} = 𝟎$ in no-intercept regression gives $h _ {i i} = 0$ and $(1 - h _ {i i})^{-1} = 1$, and $\widehat{𝒆} = 𝟎$ gives $𝟎 = 𝟎 = 𝟎$). *Proof of weak* $\le$ *and necessary-and-sufficient condition for strict* $\lt$: Because $0 \le h _ {ii} \lt 1$ for all $i$ (`Theorem 3.6`), $w _ {i}^{(1)} := (1 - h _ {ii})^{-1} - 1 = \frac{h _ {ii}}{1 - h _ {ii}} \ge 0$ and $w _ {i}^{(2)} := (1 - h _ {ii})^{-2} - (1 - h _ {ii})^{-1} = \frac{h _ {ii}}{(1 - h _ {ii})^{2}} \ge 0$ (strictly positive iff $h _ {ii} \gt 0$, i.e. $X _ {i} \ne 𝟎$). For any $v \in ℝ^{k}$, setting $u := (𝑿'𝑿)^{-1}v$ ($v \ne 𝟎 \iff u \ne 𝟎$) gives $v'(\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} - \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}})v = \sum _ {i=1}^{n}\frac{h _ {ii}}{1 - h _ {ii}}(X _ {i}'u)^{2}\widehat{e} _ {i}^{2} \ge 0$ and $v'(\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} - \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}})v = \sum _ {i=1}^{n}\frac{h _ {ii}}{(1 - h _ {ii})^{2}}(X _ {i}'u)^{2}\widehat{e} _ {i}^{2} \ge 0$, proving $\mathrm{HC0} \le \mathrm{HC2} \le \mathrm{HC3}$. Moreover, since $X _ {i}'u \ne 0 \implies X _ {i} \ne 𝟎 \implies h _ {ii} \gt 0$, both quadratic forms are strictly positive for every $v \ne 𝟎$ (strict $\lt$) **if and only if** no nonzero $u \in ℝ^{k}$ is orthogonal to $\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace$, i.e., $\mathop{\mathrm{span}}\nolimits\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace = ℝ^{k}$ (which holds with conditional probability ${1}$ when $\bar{h} \lt 1$ and $𝒆 \mid 𝑿$ has a Lebesgue density on $ℝ^{n}$, since each $\widehat{e} _ {i} = 𝒎 _ {i}'𝒆$ has $\Vert 𝒎 _ {i}\Vert^{2} = 1 - h _ {ii} \gt 0$ and hence $ℙ(\widehat{e} _ {i} = 0 \mid 𝑿) = 0$).

**Note.** The scalar leverage-weight comparison precedes (4.40). The book defers the proof to Exercise 4.10, which is marked UNVERIFIED (an exercise posed without a solution). Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 896-902; manuscript p. 114.

**Note (references).** (1) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1830-L1852)
