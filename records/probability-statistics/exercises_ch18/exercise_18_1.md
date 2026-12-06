[Probability and Statistics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.1

**Depends on:** Definition (18.4 Lr and Lr(Q) parameter distances), Definition 18.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 18.1** Let $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$ for $\theta \in[0,1]$ and assume $X \sim F=U[0,1]$. Let $N _ {1}(\epsilon, F)$ be $L _ {1}$ packing numbers.

(a) Show that $N _ {1}(\epsilon, F)$ equal the packing numbers constructed with respect to the Euclidean metric $d\left(\theta _ {1}, \theta _ {2}\right)=\left\vert\theta _ {2}-\theta _ {2}\right\vert$.

(b) Verify that $N _ {1}(\epsilon, F) \leq\lceil 1 / \epsilon\rceil$.

**Note (printed slip).** Part (a) prints the Euclidean metric as $d(\theta _ {1}, \theta _ {2}) = \vert\theta _ {2} - \theta _ {2}\vert$; read $d(\theta _ {1}, \theta _ {2}) = \vert\theta _ {1} - \theta _ {2}\vert$.

**Note (printed slip).** The exercise writes $N _ {1}(\epsilon, F)$ for the $L _ {1}$ packing numbers, whereas Definition 18.3 uses $D _ {r}(\epsilon, Q)$ for packing numbers and $N _ {r}(\epsilon, Q)$ for covering numbers.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\epsilon \gt 0}$ so $1/\epsilon$ is well-defined. Note also that the bound $\le \lceil 1/\epsilon \rceil$ in part (b) relies on Definition 18.3's strict packing separation $d(\theta _ {i}, \theta _ {j}) \gt \epsilon$ (under a non-strict separation convention $d(\theta _ {i}, \theta _ {j}) \ge \epsilon$, at $\epsilon = 1/m$ for integer $m \ge 1$ the $m + 1$ grid points $\lbrace0, 1/m, \dots, 1\rbrace$ in $[0, 1]$ would exceed $\lceil 1/\epsilon \rceil = m$).

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 495-499; manuscript p. 371.
