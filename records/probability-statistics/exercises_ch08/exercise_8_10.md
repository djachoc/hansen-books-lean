[Probability and Statistics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.10

**Depends on:** Definition 8.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.10** Let $X \sim U[0, b]$ and $M _ {n}=\max _ {i \leq n} X _ {i}$. Derive the asymptotic distribution using the following the steps.

(a) Calculate the distribution $F(x)$ of $U[0, b]$.

(b) Show

$$
    Z _ {n}=n\left(M _ {n}-b\right)=n\left(\max _ {1 \leq i \leq n} X _ {i}-b\right)=\max _ {1 \leq i \leq n} n\left(X _ {i}-b\right) .
$$

(c) Show that the CDF of $Z _ {n}$ is

$$
    G _ {n}(x)=ℙ\left[Z _ {n} \leq x\right]=\left(F\left(b+\frac{x}{n}\right)\right)^{n} .
$$

(d) Derive the limit of $G _ {n}(x)$ as $n \rightarrow \infty$ for $x\lt0$.

(e) Derive the limit of $G _ {n}(x)$ as $n \rightarrow \infty$ for $x \geq 0$.

(f) Find the asymptotic distribution of $Z _ {n}$ as $n \rightarrow \infty$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use $\lim _ {n \rightarrow \infty}\left(1+\frac{x}{n}\right)^{n}=\exp (x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $b \gt 0$ so $\mathop{\mathrm{Uniform}}\nolimits[0, b]$ is well-defined and non-degenerate, and assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. $\mathop{\mathrm{Uniform}}\nolimits[0, b]$ random variables with $M _ n = \max _ {1 \le i \le n} X _ i$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. The printed hint belongs to part (d). Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 572-586, 590-592; manuscript p. 177-178.
