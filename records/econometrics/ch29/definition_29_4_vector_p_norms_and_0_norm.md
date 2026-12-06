[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.4 vector p-norms and 0-norm)

**Depends on:** none

**Statement.**
For discussion of ridge and Lasso regression we will be making extensive use of the 1-norm and 2-norm, so it is useful to review the definition of the general p-norm. For a vector $a=\left(a _ {1}, \ldots, a _ {k}\right)^{\prime}$ the p-norm ( $p \geq 1$ ) is

$$
    \Vert a\Vert _ {p}=\left(\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert^{p}\right)^{1 / p} .
$$

Important special cases include the 1-norm

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert,
$$

the 2-norm

$$
    \Vert a\Vert _ {2}=\left(\sum _ {j=1}^{k} \mkern0mu a _ {j}^{2}\right)^{1 / 2},
$$

and the sup-norm

$$
    \Vert a\Vert _ {\infty}=\max _ {1 \leq j \leq k}\left\vert a _ {j}\right\vert .
$$

We also define the "0-norm"

$$
    \Vert a\Vert _ {0}=\sum _ {j=1}^{k} \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace,
$$

the number of non-zero elements. This is only heuristically labeled as a "norm".

**Note (addendum).** Mathematical completion: For $k \ge 1$ and $1 \le p \le \infty$, $\Vert\cdot\Vert _ {p}$ is a bona fide norm on $ℝ^{k}$ (`PiLp` in `Mathlib`), satisfying nonnegativity, definiteness ($\Vert a\Vert _ {p} = 0 \iff a = 0$), absolute homogeneity ($\Vert\alpha a\Vert _ {p} = \vert\alpha\vert\thinspace\Vert a\Vert _ {p}$ for all $\alpha \in ℝ$), and the triangle inequality (`Result (29.4 Minkowski inequality)`). By contrast, the sparsity-counting functional $\Vert a\Vert _ {0} = \sum _ {j=1}^{k} \mathbb{1}\lbrace a _ {j} \ne 0\rbrace = \vert\mathop{\mathrm{supp}}\nolimits(a)\vert$ (`Finset.card` of $\mathop{\mathrm{supp}}\nolimits(a) := \lbrace j : a _ {j} \ne 0\rbrace$) is neither a norm nor a seminorm because it violates positive homogeneity for ${\vert\alpha\vert \notin \lbrace0, 1\rbrace}$ (for example, $\Vert2a\Vert _ {0} = \Vert a\Vert _ {0} \ne 2\Vert a\Vert _ {0}$ whenever $a \ne 0$), although $(a, b) \mapsto \Vert a - b\Vert _ {0}$ is the discrete Hamming metric on $ℝ^{k}$ satisfying subadditivity $\Vert a + b\Vert _ {0} \le \Vert a\Vert _ {0} + \Vert b\Vert _ {0}$ and $\lim _ {p \downarrow 0} \sum _ {j=1}^{k} \vert a _ {j}\vert^{p} = \Vert a\Vert _ {0}$ (with $0^{0} := 0$).

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 40-70; manuscript p. 924.
