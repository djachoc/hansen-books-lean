[Probability and Statistics: records](../README.md) / [`examples_ch18`](README.md)

### Example (18.5 indicator functions continuous with probability one)

**Depends on:** Definition (18.3 empirical distribution function), Theorem 18.2

**Statement.**
The stated ULLN even allows for discontinuous functions as long as the discontinuities have zero probability.
For example, in the case of the EDF the function $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$ is discontinuous at $\theta=x$, but $g(X, \theta)$ is continuous with probability one if $X$ has a continuous distribution. Similarly, functions such as $g(Y, X, \theta)=Y \mathbb{1}\lbrace X \leq \theta\rbrace$ satisfy part (c) when $X$ has a continuous distribution.

**Note (addendum).** Mathematical completion: Three clarifications are needed to apply part (c) of Theorem 18.2 here: (1) When $X$ has a continuous distribution on $[a, b]$, the sample path $\theta \mapsto \mathbb{1}\lbrace X \le \theta\rbrace$ still has a jump of size ${1}$ at $\theta = X$ on the event $\lbrace a \lt X \le b\rbrace$, so global sample-path continuity fails with probability $ℙ(a \lt X \le b)$; what holds is $\text{pointwise-in-}\theta$ almost-sure continuity ($ℙ(\theta \mapsto \mathbb{1}\lbrace X \le \theta\rbrace \text{ is continuous at } \theta _ {0}) = ℙ(X \ne \theta _ {0}) = 1$ for every fixed $\theta _ {0}$), together with right-continuity in $\theta$, which suffices for the local-bracket proof of part (c) of Theorem 18.2. (2) Part (c) of Theorem 18.2 also requires $\Theta$ to be compact (e.g., $\theta \in [a, b]$ for $-\infty \lt a \le b \lt \infty$, or compactifying $ℝ$ to $[-\infty, +\infty]$ with endpoints ${0}$ and ${1}$). (3) For $g(Y, X, \theta) = Y\mathbb{1}\lbrace X \le \theta\rbrace$, condition 2 of Theorem 18.2 additionally requires $𝔼\vert Y\vert \lt \infty$ so that the measurable envelope $G(Y, X) = \vert Y\vert$ is integrable (compare the check-loss and quantile-indicator ULLN applications in `hansen_2022_econometrics :: Definition (24.4 check function)` and `hansen_2022_econometrics :: Theorem 24.3`).

**Note.** Section 18.5 Uniform Law of Large Numbers. Source passage: Ch_18/Ch_18.md, lines 189-190; manuscript p. 363.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
