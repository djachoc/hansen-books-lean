[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Definition 7.1

**Depends on:** none

**Statement.**
**Definition 7.1** A sequence $a _ {n}$ has the **limit** $a$, written $a _ {n} \rightarrow a$ as $n \rightarrow \infty$, or alternatively as $\lim _ {n \rightarrow \infty} a _ {n}=$ $a$, if for all ${\delta\gt0}$ there is some $n _ {\delta}\lt\infty$ such that for all $n \geq n _ {\delta},\left\vert a _ {n}-a\right\vert \leq \delta$.

**Note (addendum).** Mathematical completion: Here $(a _ {n}) _ {n \ge 1}$ is a sequence of real numbers ($a _ {n} \in ℝ$, indexed by $n \in ℕ _ {\gt0}$) and the limit $a \in ℝ$ is finite so that $\vert a _ {n} - a\vert$ is well-defined (`Filter.Tendsto` along `Filter.atTop` to `nhds a` in `Mathlib`; compare `Definition A.1`, where infinite limits $\pm\infty$ require separate one-sided definitions). The threshold $n _ {\delta} \in ℝ$ need not be an integer; by the Archimedean property of $ℝ$, there exists an integer $N _ {\delta} = \max(1, \lceil n _ {\delta} \rceil) \in ℕ _ {\gt0}$ such that $\vert a _ {n} - a\vert \le \delta$ for all integers $n \ge N _ {\delta}$. Quantifying over all ${\delta \gt 0}$ also makes the weak inequality $\vert a _ {n} - a\vert \le \delta$ equivalent to the strict inequality $\vert a _ {n} - a\vert \lt \delta$ (applying the weak condition at $\delta / 2 \gt 0$ gives $\vert a _ {n} - a\vert \le \delta / 2 \lt \delta$).

**Note.** The next paragraph uses “converges to” as a synonym for “has the limit.” Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 19-19; manuscript p. 149.
