<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch18.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 5 entries (5 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (18.4 envelope functions)

**Depends on:** Definition (18.3 empirical distribution function), Definition 18.2

**Statement.**
For example, take $g(x, \theta)=\mathbb{1}\{x \leq \theta\}$ for the EDF. This has envelope $G(x)=1$. As another example, take $g(x, \theta)=x^{\theta}$ with $x \in[0,1]$. This has envelope $G(x)=1$. As a final example, take $g(x, \theta)=x\left(y-x^{\prime} \theta\right)$ with $\|\theta\| \leq C$. This has envelope $G(x)=\|x y\|+\|x\|^{2} C$. This latter example shows that in some cases a finite envelope can only be achieved on a bounded parameter space.

**Note (addendum).** Mathematical completion: In the second example, $g(x, \theta) = x^{\theta}$ on $x \in [0, 1]$ admits the constant envelope $G(x) = 1$ only when the parameter space satisfies $\Theta \subset [0, \infty)$ (with the convention $0^{0} := 1$ when $0 \in \Theta$): if $\theta < 0$, then $x^{\theta} \to +\infty$ as $x \downarrow 0$ (and $0^{\theta}$ is undefined), so no finite envelope exists on $[0, 1]$. In the third example, writing the observation vector as $z = (x, y) \in \mathbb{R}^{k} \times \mathbb{R}$ and equipping $\mathbb{R}^{k}$ with the Euclidean norm $\|\cdot\|$, the triangle and Cauchy-Schwarz inequalities give $\|x(y - x^{\prime}\theta)\| \le \|x y\| + \|x\|\,|x^{\prime}\theta| \le \|x y\| + \|x\|^{2}\|\theta\| \le \|x y\| + \|x\|^{2}C$ for all $\|\theta\| \le C$, yielding the Borel-measurable envelope $G(x, y) = \|x y\| + \|x\|^{2}C$ (requiring $\mathbb{E}\|X Y\| + C\mathbb{E}\|X\|^{2} < \infty$ for ULLN applications as in `hansen_2022_econometrics :: Theorem 22.2`).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 110-110; manuscript p. 359.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (18.4 power function bracketing)

**Depends on:** Definition (18.4 Lr and Lr(Q) parameter distances), Definition (18.4 bracket and bracket cover), Definition 18.4

**Statement.**
Bracketing is illustrated in Figure 18.5. Displayed is the region $[0,1]^{2}$. Consider the function $g(x, \theta)=$ $x^{\theta}$ with $X \sim U[0,1]$. Displayed is the function $g(x, \theta)$ for seven values of $\theta$. The values have been selected so that the $L_{2}$ distance is equal between each neighboring pair. Thus the region between the lowest and highest functions contains six brackets.

**Note (addendum).** Mathematical completion: Assume $0 \le \theta_{0} < \theta_{1} < \dots < \theta_{6} < \infty$ (with $0^{0} := 1$). Because $\theta \mapsto x^{\theta}$ is nonincreasing on $x \in [0, 1]$, each parameter subinterval $[\theta_{j-1}, \theta_{j}]$ ($j = 1, \dots, 6$) is covered by the order-reversed bracket $[\ell_{j}, u_{j}] = [x^{\theta_{j}}, x^{\theta_{j-1}}]$. Under $X \sim \mathrm{Uniform}[0, 1]$, direct integration gives the exact squared $L_{2}$ bracket width $\|x^{\theta_{j-1}} - x^{\theta_{j}}\|_{2}^{2} = \int_{0}^{1}(x^{2\theta_{j-1}} - 2x^{\theta_{j-1}+\theta_{j}} + x^{2\theta_{j}})\,dx = \frac{1}{2\theta_{j-1}+1} - \frac{2}{\theta_{j-1}+\theta_{j}+1} + \frac{1}{2\theta_{j}+1} = \frac{2(\theta_{j} - \theta_{j-1})^{2}}{(2\theta_{j-1}+1)(\theta_{j-1}+\theta_{j}+1)(2\theta_{j}+1)}$; since $t \mapsto \|x^{\theta_{j-1}} - x^{t}\|_{2}$ is continuous and strictly increasing on $[\theta_{j-1}, \infty)$, the Intermediate Value Theorem yields unique grid points with equal neighboring $L_{2}$ widths (moreover, writing $u(\theta) = (2\theta + 1)^{-1/2} \in (0, 1]$ gives $\|x^{\theta_{j-1}} - x^{\theta_{j}}\|_{2} \le \sqrt{2}(u(\theta_{j-1}) - u(\theta_{j}))$, which bounds $N_{[]}(\epsilon, L_{2})$ at rate $O(\epsilon^{-1})$ even on $[0, \infty)$).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 144-144; manuscript p. 361.

---

### Example (18.4 EDF bracketing and covering numbers)

**Depends on:** Definition (18.3 empirical distribution function), Definition 18.2, Definition 18.3, Definition (18.4 bracket and bracket cover), Definition 18.4, Result (18.4 covering bound from bracketing numbers), Definition 11.2

**Statement.**
To illustrate, take the empirical distribution function, for which $g(x, \theta)=\mathbb{1}\{x \leq \theta\}$. Recall the quantile function $q(\alpha)$ of a distribution $Q(x)$ (Definition 11.2). Given $\epsilon$ set $N=2 \epsilon^{-r}, \theta_{j}=q(j / N), \ell_{j}(x)=$ $\mathbb{1}\left\{x \leq \theta_{j}\right\}$ and $u_{j}(x)=\mathbb{1}\left\{x \leq \theta_{j-1}\right\}$. The pair $\left[\ell_{j}, u_{j}\right]$ brackets $\mathbb{1}\{x \leq \theta\}$ for $\theta_{j-1}<\theta \leq \theta_{j}$. It is useful to observe that $(j / N) \leq Q\left(\theta_{j}\right)<(j+1) / N$. The bracket satisfies $\left\|u_{j}(X)-\ell_{j}(X)\right\|_{Q, r}=\left(Q\left(\theta_{j}\right)-Q\left(\theta_{j-1}\right)\right)^{1 / r} \leq$ $(2 / N)^{1 / r}=\epsilon$. Thus $N_{[]}\left(\epsilon, L_{r}(Q)\right) \leq 2 \epsilon^{-r}$. From the relationship between bracketing and covering numbers we deduce that $N_{r}(\epsilon, Q) \leq 2^{1-r} \epsilon^{-r}$. Both are independent of $Q$ and $\|G\|_{Q, r} \leq 1$ so $N_{[]}\left(\epsilon, L_{r}\right) \leq 2 \epsilon^{-r}$ and $N_{r}(\epsilon) \leq 2^{1-r} \epsilon^{-r}$.

**Note (printed slip).** The passage prints $\ell_{j}(x) = \mathbb{1}\{x \leq \theta_{j}\}$ and $u_{j}(x) = \mathbb{1}\{x \leq \theta_{j-1}\}$, reversing the lower and upper brackets since $\theta_{j-1} \leq \theta_{j}$; read $\ell_{j}(x) = \mathbb{1}\{x \leq \theta_{j-1}\}$ and $u_{j}(x) = \mathbb{1}\{x \leq \theta_{j}\}$.

**Note (addendum).** The inequality $Q(\theta_{j}) < (j+1)/N$ for $\theta_{j} = q(j/N)$ holds for continuous $Q$ but fails when $Q$ has large point masses (for example, an atom of mass exceeding $2/N$ forces $Q(\theta_{j}) > (j+1)/N$ and $Q(\theta_{j}) - Q(\theta_{j-1}) > 2/N$ for some $j$). For general distributions with atoms, bracketing $\theta_{j-1} \leq \theta < \theta_{j}$ by $\ell_{j}(x) = \mathbb{1}\{x \leq \theta_{j-1}\}$ and the strict upper indicator $u_{j}(x) = \mathbb{1}\{x < \theta_{j}\}$ (with $[0, \mathbb{1}\{x < \theta_{1}\}]$ below $\theta_{1}$ and $[\mathbb{1}\{x \leq \theta_{N-1}\}, 1]$ from $\theta_{N-1}$ upward) restores the bound via $Q(\theta_{j}-) \leq j/N \leq Q(\theta_{j})$.

**Note (addendum).** Mathematical completion: Three further analytical refinements make the bounds exact for all $\epsilon > 0$ (compare van der Vaart (1998, Example 19.6)): (1) Because $2\epsilon^{-r}$ need not be an integer and each corrected quantile-grid bracket on $(-\infty, \theta_{1}), [\theta_{1}, \theta_{2}), \dots, [\theta_{N-1}, \infty)$ actually has $L_{r}(Q)$-norm at most $(1/N)^{1/r}$, setting the integer $N = \lceil \epsilon^{-r} \rceil$ for $\epsilon \in (0, 1]$ yields $N_{[]}(\epsilon, L_{r}(Q)) \le \lceil \epsilon^{-r} \rceil \le \epsilon^{-r} + 1 \le 2\epsilon^{-r}$ for $0 < \epsilon \le 1$, whereas for $\epsilon > 1$ the single bracket $[0, 1]$ gives $N_{[]}(\epsilon, L_{r}(Q)) = 1$ (while $2\epsilon^{-r}$ eventually drops below $1$). (2) Substituting $2\epsilon$ into $N_{[]}(\delta, L_{r}(Q)) \le 2\delta^{-r}$ requires $2\epsilon \le 1$, i.e., $0 < \epsilon \le 1/2$ (for example, at $r = 2$ and $\epsilon = 3/4$, $2^{1-r}\epsilon^{-r} = 8/9 < 1$, which cannot bound $N_{2}(3/4, Q) \ge 1$), and uses external closed balls; for Definition 18.3's internal open balls, since $d_{Q, r}(\theta_{1}, \theta_{2}) = |Q(\theta_{1}) - Q(\theta_{2})|^{1/r}$ and $Q(\mathbb{R}) \subset [0, 1]$, partitioning $[0, 1]$ into $M = \lfloor \epsilon^{-r} \rfloor + 1$ intervals of length $1/M < \epsilon^{r}$ and choosing one $\theta_{m}^{*} \in \mathbb{R}$ in each nonempty preimage gives the universal internal bound $N_{r}(\epsilon, Q) \le \lfloor \epsilon^{-r} \rfloor + 1$ for every $\epsilon > 0$ and every $Q$. (3) In the final sentence, since $\delta \mapsto N_{r}(\delta, Q)$ is nonincreasing in the radius $\delta$, deducing $N_{r}(\epsilon) = \sup_{Q}N_{r}(\epsilon\|G\|_{Q, r}, Q) = \sup_{Q}N_{r}(\epsilon, Q)$ relies on the exact equality $\|G\|_{Q, r} = (\int 1^{r}\,dQ)^{1/r} = 1$ (specifically $\|G\|_{Q, r} \ge 1$, rather than the printed upper bound $\|G\|_{Q, r} \le 1$) for $G(x) \equiv 1$ under every probability measure $Q$.

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 152-152; manuscript p. 361-362.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (18.5 indicator functions continuous with probability one)

**Depends on:** Definition (18.3 empirical distribution function), Theorem 18.2

**Statement.**
The stated ULLN even allows for discontinuous functions as long as the discontinuities have zero probability.
For example, in the case of the EDF the function $g(x, \theta)=\mathbb{1}\{x \leq \theta\}$ is discontinuous at $\theta=x$, but $g(X, \theta)$ is continuous with probability one if $X$ has a continuous distribution. Similarly, functions such as $g(Y, X, \theta)=Y \mathbb{1}\{X \leq \theta\}$ satisfy part (c) when $X$ has a continuous distribution.

**Note (addendum).** Mathematical completion: Three clarifications are needed to apply part (c) of Theorem 18.2 here: (1) When $X$ has a continuous distribution on $[a, b]$, the sample path $\theta \mapsto \mathbb{1}\{X \le \theta\}$ still has a jump of size $1$ at $\theta = X$ on the event $\{a < X \le b\}$, so global sample-path continuity fails with probability $\mathbb{P}(a < X \le b)$; what holds is pointwise-in-$\theta$ almost-sure continuity ($\mathbb{P}(\theta \mapsto \mathbb{1}\{X \le \theta\} \text{ is continuous at } \theta_{0}) = \mathbb{P}(X \ne \theta_{0}) = 1$ for every fixed $\theta_{0}$), together with right-continuity in $\theta$, which suffices for the local-bracket proof of part (c) of Theorem 18.2. (2) Part (c) of Theorem 18.2 also requires $\Theta$ to be compact (e.g., $\theta \in [a, b]$ for $-\infty < a \le b < \infty$, or compactifying $\mathbb{R}$ to $[-\infty, +\infty]$ with endpoints $0$ and $1$). (3) For $g(Y, X, \theta) = Y\mathbb{1}\{X \le \theta\}$, condition 2 of Theorem 18.2 additionally requires $\mathbb{E}|Y| < \infty$ so that the measurable envelope $G(Y, X) = |Y|$ is integrable (compare the check-loss and quantile-indicator ULLN applications in `hansen_2022_econometrics :: Definition (24.4 check function)` and `hansen_2022_econometrics :: Theorem 24.3`).

**Note.** Section 18.5 Uniform Law of Large Numbers. Source passage: Ch_18/Ch_18.md, lines 189-190; manuscript p. 363.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (18.8 uniform and normal empirical processes)

**Depends on:** Definition (18.3 empirical distribution function), Definition (18.6 normalized empirical distribution function)

**Statement.**
We illustrate in Figures 18.6 (uniform random variables) and 18.7 (normal random variables). In each Figure, panel (a) displays the empirical distribution function calculated on a random sample of $n=100$ observations. Panel (b) displays the normalized empirical distribution function (18.5). In Figure 18.6 (uniform random variables) the empirical distribution function is close to a straight line, as the true distribution function is linear. The normalized empirical distribution has domain [0,1]. In Figure 18.7 (normal random variables) the empirical distribution function is has the curved shape of the normal distribution. The normalized empirical distribution has domain $\mathbb{R}$ and we display for the region [-4, 4]. The process has more variation in the center of the domain than at the edges, since this region has the greatest number of observations.

**Referenced equations:**

$$
\nu_{n}(\theta)=\sqrt{n}\left(F_{n}(\theta)-F(\theta)\right) . \tag{18.5}
$$

**Note (addendum).** Mathematical completion: Analytically, for any i.i.d. sample with CDF $F$, both the exact finite-sample and asymptotic pointwise variance of $\nu_{n}(\theta) = \sqrt{n}(F_{n}(\theta) - F(\theta))$ equal $\operatorname{var}(\nu_{n}(\theta)) = F(\theta)(1 - F(\theta))$, which is uniquely maximized over $F(\theta) \in [0, 1]$ at medians $F(\theta) = 1/2$ ($\theta = 1/2$ for $\mathrm{Uniform}[0, 1]$ and $\theta = 0$ for $\mathrm{N}(0, 1)$, where $\operatorname{var}(\nu_{n}(\theta)) = 1/4$) and decays to $0$ as $F(\theta) \to 0$ or $F(\theta) \to 1$ ($\theta \to \pm\infty$ for $\mathrm{N}(0, 1)$). Likewise, when $F$ has a continuous density $f$, the local increment variance over $[\theta, \theta + \Delta\theta]$ ($\Delta\theta > 0$) satisfies $\operatorname{var}(\nu_{n}(\theta + \Delta\theta) - \nu_{n}(\theta)) = (F(\theta + \Delta\theta) - F(\theta))(1 - (F(\theta + \Delta\theta) - F(\theta))) = f(\theta)\,\Delta\theta + o(\Delta\theta)$, explaining why local sample-path fluctuations are uniform across $[0, 1]$ for $\mathrm{Uniform}[0, 1]$ ($f \equiv 1$) and concentrated near the mode $\theta = 0$ for $\mathrm{N}(0, 1)$ ($f = \phi$).

**Note.** Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 413-413; manuscript p. 368-369.
