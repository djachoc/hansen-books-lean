[Probability and Statistics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.3

**Depends on:** Definition (18.6 stochastic process), Definition 18.6, Definition 18.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 18.3** Define $\nu _ {n}(\theta)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} \mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace$ for $\theta \in[0,1]$ where $𝔼[X]=0$ and $𝔼\left[X^{2}\right]=1$.

(a) Show that $\nu _ {n}(\theta)$ is stochastically equicontinuous.

(b) Find the stochastic process $\nu(\theta)$ which has asymptotic finite dimensional distributions of $\nu _ {n}(\theta)$.

(c) Show that $\nu _ {n} \xrightarrow[d]{ } \nu$.

**Note (addendum).** As posed, $\nu _ {n}(\theta) = \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} \mathbb{1}\lbrace X _ {i} \leq \theta\rbrace$ omits subtracting the mean $𝔼[X _ {i} \mathbb{1}\lbrace X _ {i} \leq \theta\rbrace]$ (compare (18.2)), which is nonzero even though $𝔼[X] = 0$: for any i.i.d. sequence with $𝔼[X] = 0$ and $𝔼[X^{2}] = 1$, $𝔼[X \mathbb{1}\lbrace X \leq 0\rbrace] \lt 0$, so at $\theta = 0 \in [0, 1]$ the uncentered sum $\nu _ {n}(0)$ diverges to $-\infty$ in probability and parts (b)-(c) fail (and part (a) also fails whenever $ℙ(0 \lt X \leq 1) \gt 0$). Read $\nu _ {n}(\theta) = \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} (X _ {i} \mathbb{1}\lbrace X _ {i} \leq \theta\rbrace - 𝔼[X _ {i} \mathbb{1}\lbrace X _ {i} \leq \theta\rbrace])$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. scalar random variables distributed as $X$ with $𝔼[X] = 0$ and $𝔼[X^{2}] = 1$, and read $\nu _ {n}(\theta)$ in its centered form (18.2) as noted above. Moreover, for arbitrary discrete laws satisfying $𝔼[X] = 0$ and $𝔼[X^{2}] = 1$—for instance $ℙ(X _ {i} = \pm 1) = 1/2$, where even after centering $\vert\nu _ {n}(1) - \nu _ {n}(1 - \delta)\vert = \vert n^{-1/2}\sum _ {i=1}^{n}(\mathbb{1}\lbrace X _ {i} = 1\rbrace - 1/2)\vert \xrightarrow{d} \vert\mathrm{N}(0, 1/4)\vert$ for every $\delta \in (0, 1)$—stochastic equicontinuity in part (a) holds unconditionally with respect to the intrinsic $L _ {2}$ semimetric $d _ {2}(\theta _ {1}, \theta _ {2}) = (𝔼[X^{2}\mathbb{1}\lbrace\theta _ {1} \wedge \theta _ {2} \lt X \le \theta _ {1} \vee \theta _ {2}\rbrace])^{1/2}$, whereas stochastic equicontinuity under Definition 18.7's default Euclidean metric $\vert\theta _ {1} - \theta _ {2}\vert$ additionally requires $X$ to have no atoms in $(0, 1]$.

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 509-515; manuscript p. 371.
