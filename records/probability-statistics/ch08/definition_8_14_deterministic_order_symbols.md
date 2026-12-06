[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Definition (8.14 deterministic order symbols)

**Depends on:** none

**Statement.**
It might be useful to review the common notation for non-random convergence and boundedness. Let $x _ {n}$ and $a _ {n}, n=1,2, \ldots$, be non-random sequences. The notation

$$
    x _ {n}=o(1)
$$

(pronounced "small oh-one") is equivalent to $x _ {n} \rightarrow 0$ as $n \rightarrow \infty$. The notation

$$
    x _ {n}=o\left(a _ {n}\right)
$$

is equivalent to $a _ {n}^{-1} x _ {n} \rightarrow 0$ as $n \rightarrow \infty$. The notation

$$
    x _ {n}=O(1)
$$

(pronounced "big oh-one") means that $x _ {n}$ is bounded uniformly in $n$ – there exists an $M\lt\infty$ such that $\left\vert x _ {n}\right\vert \leq M$ for all $n$. The notation

$$
    x _ {n}=O\left(a _ {n}\right)
$$

is equivalent to $a _ {n}^{-1} x _ {n}=O(1)$.

**Note (addendum).** Mathematical completion: Defining $x _ n = o(a _ n)$ and $x _ n = O(a _ n)$ via the ratio $a _ n^{-1}x _ n$ implicitly requires $a _ n \ne 0$ (customarily $a _ n \gt 0$) for all $n \ge 1$ (or for all $n \ge N _ 0$, with $O(1)$ understood asymptotically as $\limsup _ {n \to \infty}\vert x _ n\vert \lt \infty$; cf. `Definition 7.1`). In `Mathlib` (`Asymptotics.IsLittleO` and `Asymptotics.IsBigO`), the division-free $\text{definitions—}x _ n = o(a _ n)$ iff $\forall \epsilon \gt 0,\thinspace \exists N _ \epsilon,\thinspace \forall n \ge N _ \epsilon,\thinspace \Vert x _ n\Vert \le \epsilon \vert a _ n\vert$, and $x _ n = O(a _ n)$ iff $\exists M \lt \infty,\thinspace \exists N _ 0,\thinspace \forall n \ge N _ 0,\thinspace \Vert x _ n\Vert \le M\vert a _ n\vert$—avoid dividing by $a _ n$ and extend directly to vector or matrix sequences $x _ n$ via $\Vert x _ n\Vert$. Note also that the `=` sign in $x _ n = o(a _ n)$ and $x _ n = O(a _ n)$ is asymmetric set-membership notation ($x _ n \in o(a _ n){}$).

**Note.** Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 314-338; manuscript p. 173.
