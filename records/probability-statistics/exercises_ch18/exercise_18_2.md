[Probability and Statistics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.2

**Depends on:** Definition (18.2 sample average function), Definition (18.2 normalized sample average process), Definition 18.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 18.2** Find conditions under which sample averages of the following functions are stochastically equicontinuous.

(a) $g(X, \theta)=X \theta$ for $\theta \in[0,1]$.

(b) $g(X, \theta)=X \theta^{2}$ for $\theta \in[0,1]$.

(c) $g(X, \theta)=X / \theta$ for $\theta \in[a, 1]$ and $a\gt0$. Can $a=0$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. random variables (in $ℝ$, or $ℝ^{d}$ under Euclidean norm) and stochastic equicontinuity is evaluated with respect to Definition 18.7's default Euclidean metric $d(\theta _ {1}, \theta _ {2}) = \vert\theta _ {1} - \theta _ {2}\vert$. Clarify also that 'sample averages' refers to the normalized sample average process $\nu _ {n}(\theta) = n^{-1/2}\sum _ {i=1}^{n}(g(X _ {i}, \theta) - 𝔼[g(X _ {i}, \theta)])$ in (18.2) analyzed throughout Section 18.6 and Section 18.7 (rather than the unnormalized average $\bar{g} _ {n}(\theta)$ in (18.1), which requires weaker moment conditions), and in part (c) restrict to $0 \lt a \le 1$ so $[a, 1]$ is nonempty, interpreting 'Can $a = 0$?' as asking whether stochastic equicontinuity holds over the half-open interval $\theta \in (0, 1]$ since $X/\theta$ is undefined at $\theta = 0$.

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 501-507; manuscript p. 371.
