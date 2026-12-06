<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch18.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 5 entries (5 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (18.4 envelope functions)

**Depends on:** Definition (18.3 empirical distribution function), Definition 18.2

**Statement.**
For example, take $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$ for the EDF. This has envelope $G(x)=1$. As another example, take $g(x, \theta)=x^{\theta}$ with $x \in[0,1]$. This has envelope $G(x)=1$. As a final example, take $g(x, \theta)=x\left(y-x^{\prime} \theta\right)$ with $\Vert\theta\Vert \leq C$. This has envelope $G(x)=\Vert x y\Vert+\Vert x\Vert^{2} C$. This latter example shows that in some cases a finite envelope can only be achieved on a bounded parameter space.

**Note (addendum).** Mathematical completion: In the second example, $g(x, \theta) = x^{\theta}$ on $x \in [0, 1]$ admits the constant envelope $G(x) = 1$ only when the parameter space satisfies $\Theta \subset [0, \infty)$ (with the convention $0^{0} := 1$ when ${0 \in \Theta}$): if ${\theta \lt 0}$, then $x^{\theta} \to +\infty$ as $x \downarrow 0$ (and $0^{\theta}$ is undefined), so no finite envelope exists on $[0, 1]$. In the third example, writing the observation vector as $z = (x, y) \in ℝ^{k} \times ℝ$ and equipping $ℝ^{k}$ with the Euclidean norm $\Vert\cdot\Vert$, the triangle and Cauchy-Schwarz inequalities give $\Vert x(y - x^{\prime}\theta)\Vert \le \Vert x y\Vert + \Vert x\Vert\thinspace\vert x^{\prime}\theta\vert \le \Vert x y\Vert + \Vert x\Vert^{2}\Vert\theta\Vert \le \Vert x y\Vert + \Vert x\Vert^{2}C$ for all $\Vert\theta\Vert \le C$, yielding the Borel-measurable envelope $G(x, y) = \Vert x y\Vert + \Vert x\Vert^{2}C$ (requiring $𝔼\Vert X Y\Vert + C𝔼\Vert X\Vert^{2} \lt \infty$ for ULLN applications as in `hansen_2022_econometrics :: Theorem 22.2`).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 110-110; manuscript p. 359.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (18.4 power function bracketing)

**Depends on:** Definition (18.4 Lr and Lr(Q) parameter distances), Definition (18.4 bracket and bracket cover), Definition 18.4

**Statement.**
Bracketing is illustrated in Figure 18.5. Displayed is the region $[0,1]^{2}$. Consider the function $g(x, \theta)=$ $x^{\theta}$ with $X \sim U[0,1]$. Displayed is the function $g(x, \theta)$ for seven values of $\theta$. The values have been selected so that the $L _ {2}$ distance is equal between each neighboring pair. Thus the region between the lowest and highest functions contains six brackets.

**Note (addendum).** Mathematical completion: Assume $0 \le \theta _ {0} \lt \theta _ {1} \lt \dots \lt \theta _ {6} \lt \infty$ (with $0^{0} := 1$). Because $\theta \mapsto x^{\theta}$ is nonincreasing on $x \in [0, 1]$, each parameter subinterval $[\theta _ {j-1}, \theta _ {j}]$ ($j = 1, \dots, 6$) is covered by the order-reversed bracket $[\ell _ {j}, u _ {j}] = [x^{\theta _ {j}}, x^{\theta _ {j-1}}]$. Under $X \sim \mathrm{Uniform}[0, 1]$, direct integration gives the exact squared $L _ {2}$ bracket width $\Vert x^{\theta _ {j-1}} - x^{\theta _ {j}}\Vert _ {2}^{2} = \int _ {0}^{1}(x^{2\theta _ {j-1}} - 2x^{\theta _ {j-1}+\theta _ {j}} + x^{2\theta _ {j}})\thinspace dx = \frac{1}{2\theta _ {j-1}+1} - \frac{2}{\theta _ {j-1}+\theta _ {j}+1} + \frac{1}{2\theta _ {j}+1} = \frac{2(\theta _ {j} - \theta _ {j-1})^{2}}{(2\theta _ {j-1}+1)(\theta _ {j-1}+\theta _ {j}+1)(2\theta _ {j}+1)}$; since $t \mapsto \Vert x^{\theta _ {j-1}} - x^{t}\Vert _ {2}$ is continuous and strictly increasing on $[\theta _ {j-1}, \infty)$, the Intermediate Value Theorem yields unique grid points with equal neighboring $L _ {2}$ widths (moreover, writing $u(\theta) = (2\theta + 1)^{-1/2} \in (0, 1]$ gives $\Vert x^{\theta _ {j-1}} - x^{\theta _ {j}}\Vert _ {2} \le \sqrt{2}(u(\theta _ {j-1}) - u(\theta _ {j}))$, which bounds $N _ {[]}(\epsilon, L _ {2})$ at rate $O(\epsilon^{-1})$ even on $[0, \infty){}$).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 144-144; manuscript p. 361.

---

### Example (18.4 EDF bracketing and covering numbers)

**Depends on:** Definition (18.3 empirical distribution function), Definition 18.2, Definition 18.3, Definition (18.4 bracket and bracket cover), Definition 18.4, Result (18.4 covering bound from bracketing numbers), Definition 11.2

**Statement.**
To illustrate, take the empirical distribution function, for which $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$. Recall the quantile function $q(\alpha)$ of a distribution $Q(x)$ (Definition 11.2). Given $\epsilon$ set $N=2 \epsilon^{-r}, \theta _ {j}=q(j / N), \ell _ {j}(x)=$ $\mathbb{1}\left\lbrace x \leq \theta _ {j}\right\rbrace$ and $u _ {j}(x)=\mathbb{1}\left\lbrace x \leq \theta _ {j-1}\right\rbrace$. The pair $\left[\ell _ {j}, u _ {j}\right]$ brackets $\mathbb{1}\lbrace x \leq \theta\rbrace$ for $\theta _ {j-1}\lt\theta \leq \theta _ {j}$. It is useful to observe that $(j / N) \leq Q\left(\theta _ {j}\right)\lt(j+1) / N$. The bracket satisfies $\left\Vert u _ {j}(X)-\ell _ {j}(X)\right\Vert _ {Q, r}=\left(Q\left(\theta _ {j}\right)-Q\left(\theta _ {j-1}\right)\right)^{1 / r} \leq$ $(2 / N)^{1 / r}=\epsilon$. Thus $N _ {[]}\left(\epsilon, L _ {r}(Q)\right) \leq 2 \epsilon^{-r}$. From the relationship between bracketing and covering numbers we deduce that $N _ {r}(\epsilon, Q) \leq 2^{1-r} \epsilon^{-r}$. Both are independent of $Q$ and $\Vert G\Vert _ {Q, r} \leq 1$ so $N _ {[]}\left(\epsilon, L _ {r}\right) \leq 2 \epsilon^{-r}$ and $N _ {r}(\epsilon) \leq 2^{1-r} \epsilon^{-r}$.

**Note (printed slip).** The passage prints $\ell _ {j}(x) = \mathbb{1}\lbrace x \leq \theta _ {j}\rbrace$ and $u _ {j}(x) = \mathbb{1}\lbrace x \leq \theta _ {j-1}\rbrace$, reversing the lower and upper brackets since $\theta _ {j-1} \leq \theta _ {j}$; read $\ell _ {j}(x) = \mathbb{1}\lbrace x \leq \theta _ {j-1}\rbrace$ and $u _ {j}(x) = \mathbb{1}\lbrace x \leq \theta _ {j}\rbrace$.

**Note (addendum).** The inequality $Q(\theta _ {j}) \lt (j+1)/N$ for $\theta _ {j} = q(j/N)$ holds for continuous $Q$ but fails when $Q$ has large point masses (for example, an atom of mass exceeding ${2}/N$ forces $Q(\theta _ {j}) \gt (j+1)/N$ and $Q(\theta _ {j}) - Q(\theta _ {j-1}) \gt 2/N$ for some $j$). For general distributions with atoms, bracketing $\theta _ {j-1} \leq \theta \lt \theta _ {j}$ by $\ell _ {j}(x) = \mathbb{1}\lbrace x \leq \theta _ {j-1}\rbrace$ and the strict upper indicator $u _ {j}(x) = \mathbb{1}\lbrace x \lt \theta _ {j}\rbrace$ (with $[0, \mathbb{1}\lbrace x \lt \theta _ {1}\rbrace]$ below $\theta _ {1}$ and $[\mathbb{1}\lbrace x \leq \theta _ {N-1}\rbrace, 1]$ from $\theta _ {N-1}$ upward) restores the bound via $Q(\theta _ {j}-) \leq j/N \leq Q(\theta _ {j})$.

**Note (addendum).** Mathematical completion: Three further analytical refinements make the bounds exact for all ${\epsilon \gt 0}$ (compare van der Vaart (1998, Example 19.6)): (1) Because $2\epsilon^{-r}$ need not be an integer and each corrected quantile-grid bracket on $(-\infty, \theta _ {1}), [\theta _ {1}, \theta _ {2}), \dots, [\theta _ {N-1}, \infty)$ actually has $L _ {r}(Q)$-norm at most $(1/N)^{1/r}$, setting the integer $N = \lceil \epsilon^{-r} \rceil$ for $\epsilon \in (0, 1]$ yields $N _ {[]}(\epsilon, L _ {r}(Q)) \le \lceil \epsilon^{-r} \rceil \le \epsilon^{-r} + 1 \le 2\epsilon^{-r}$ for ${0 \lt \epsilon \le 1}$, whereas for ${\epsilon \gt 1}$ the single bracket $[0, 1]$ gives $N _ {[]}(\epsilon, L _ {r}(Q)) = 1$ (while $2\epsilon^{-r}$ eventually drops below ${1}$). (2) Substituting ${2\epsilon}$ into $N _ {[]}(\delta, L _ {r}(Q)) \le 2\delta^{-r}$ requires ${2\epsilon \le 1}$, i.e., $0 \lt \epsilon \le 1/2$ (for example, at $r = 2$ and $\epsilon = 3/4$, $2^{1-r}\epsilon^{-r} = 8/9 \lt 1$, which cannot bound $N _ {2}(3/4, Q) \ge 1$), and uses external closed balls; for Definition 18.3's internal open balls, since $d _ {Q, r}(\theta _ {1}, \theta _ {2}) = \vert Q(\theta _ {1}) - Q(\theta _ {2})\vert^{1/r}$ and $Q(ℝ) \subset [0, 1]$, partitioning $[0, 1]$ into $M = \lfloor \epsilon^{-r} \rfloor + 1$ intervals of length $1/M \lt \epsilon^{r}$ and choosing one $\theta _ {m}^{\ast} \in ℝ$ in each nonempty preimage gives the universal internal bound $N _ {r}(\epsilon, Q) \le \lfloor \epsilon^{-r} \rfloor + 1$ for every ${\epsilon \gt 0}$ and every $Q$. (3) In the final sentence, since $\delta \mapsto N _ {r}(\delta, Q)$ is nonincreasing in the radius $\delta$, deducing $N _ {r}(\epsilon) = \sup _ {Q}N _ {r}(\epsilon\Vert G\Vert _ {Q, r}, Q) = \sup _ {Q}N _ {r}(\epsilon, Q)$ relies on the exact equality $\Vert G\Vert _ {Q, r} = (\int 1^{r}\thinspace dQ)^{1/r} = 1$ (specifically $\Vert G\Vert _ {Q, r} \ge 1$, rather than the printed upper bound $\Vert G\Vert _ {Q, r} \le 1$) for $G(x) \equiv 1$ under every probability measure $Q$.

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 152-152; manuscript p. 361-362.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (18.5 indicator functions continuous with probability one)

**Depends on:** Definition (18.3 empirical distribution function), Theorem 18.2

**Statement.**
The stated ULLN even allows for discontinuous functions as long as the discontinuities have zero probability.
For example, in the case of the EDF the function $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$ is discontinuous at $\theta=x$, but $g(X, \theta)$ is continuous with probability one if $X$ has a continuous distribution. Similarly, functions such as $g(Y, X, \theta)=Y \mathbb{1}\lbrace X \leq \theta\rbrace$ satisfy part (c) when $X$ has a continuous distribution.

**Note (addendum).** Mathematical completion: Three clarifications are needed to apply part (c) of Theorem 18.2 here: (1) When $X$ has a continuous distribution on $[a, b]$, the sample path $\theta \mapsto \mathbb{1}\lbrace X \le \theta\rbrace$ still has a jump of size ${1}$ at $\theta = X$ on the event $\lbrace a \lt X \le b\rbrace$, so global sample-path continuity fails with probability $ℙ(a \lt X \le b)$; what holds is $\text{pointwise-in-}\theta$ almost-sure continuity ($ℙ(\theta \mapsto \mathbb{1}\lbrace X \le \theta\rbrace \text{ is continuous at } \theta _ {0}) = ℙ(X \ne \theta _ {0}) = 1$ for every fixed $\theta _ {0}$), together with right-continuity in $\theta$, which suffices for the local-bracket proof of part (c) of Theorem 18.2. (2) Part (c) of Theorem 18.2 also requires $\Theta$ to be compact (e.g., $\theta \in [a, b]$ for $-\infty \lt a \le b \lt \infty$, or compactifying $ℝ$ to $[-\infty, +\infty]$ with endpoints ${0}$ and ${1}$). (3) For $g(Y, X, \theta) = Y\mathbb{1}\lbrace X \le \theta\rbrace$, condition 2 of Theorem 18.2 additionally requires $𝔼\vert Y\vert \lt \infty$ so that the measurable envelope $G(Y, X) = \vert Y\vert$ is integrable (compare the check-loss and quantile-indicator ULLN applications in `hansen_2022_econometrics :: Definition (24.4 check function)` and `hansen_2022_econometrics :: Theorem 24.3`).

**Note.** Section 18.5 Uniform Law of Large Numbers. Source passage: Ch_18/Ch_18.md, lines 189-190; manuscript p. 363.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (18.8 uniform and normal empirical processes)

**Depends on:** Definition (18.3 empirical distribution function), Definition (18.6 normalized empirical distribution function)

**Statement.**
We illustrate in Figures 18.6 (uniform random variables) and 18.7 (normal random variables). In each Figure, panel (a) displays the empirical distribution function calculated on a random sample of $n=100$ observations. Panel (b) displays the normalized empirical distribution function (18.5). In Figure 18.6 (uniform random variables) the empirical distribution function is close to a straight line, as the true distribution function is linear. The normalized empirical distribution has domain [0,1]. In Figure 18.7 (normal random variables) the empirical distribution function is has the curved shape of the normal distribution. The normalized empirical distribution has domain $ℝ$ and we display for the region [-4, 4]. The process has more variation in the center of the domain than at the edges, since this region has the greatest number of observations.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Note (addendum).** Mathematical completion: Analytically, for any i.i.d. sample with CDF $F$, both the exact finite-sample and asymptotic pointwise variance of $\nu _ {n}(\theta) = \sqrt{n}(F _ {n}(\theta) - F(\theta))$ equal $\mathop{\mathrm{var}}\nolimits(\nu _ {n}(\theta)) = F(\theta)(1 - F(\theta))$, which is uniquely maximized over $F(\theta) \in [0, 1]$ at medians $F(\theta) = 1/2$ ($\theta = 1/2$ for $\mathrm{Uniform}[0, 1]$ and $\theta = 0$ for $\mathrm{N}(0, 1)$, where $\mathop{\mathrm{var}}\nolimits(\nu _ {n}(\theta)) = 1/4$) and decays to ${0}$ as $F(\theta) \to 0$ or $F(\theta) \to 1$ ($\theta \to \pm\infty$ for $\mathrm{N}(0, 1){}$). Likewise, when $F$ has a continuous density $f$, the local increment variance over $[\theta, \theta + \Delta\theta]$ (${\Delta\theta \gt 0}$) satisfies $\mathop{\mathrm{var}}\nolimits(\nu _ {n}(\theta + \Delta\theta) - \nu _ {n}(\theta)) = (F(\theta + \Delta\theta) - F(\theta))(1 - (F(\theta + \Delta\theta) - F(\theta))) = f(\theta)\thinspace\Delta\theta + o(\Delta\theta)$, explaining why local sample-path fluctuations are uniform across $[0, 1]$ for $\mathrm{Uniform}[0, 1]$ ($f \equiv 1$) and concentrated near the mode $\theta = 0$ for $\mathrm{N}(0, 1)$ ($f = \phi$).

**Note.** Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 413-413; manuscript p. 368-369.
