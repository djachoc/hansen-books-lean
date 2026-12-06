[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.12 empirical distribution function)

**Depends on:** none

**Statement.**
Recall that the distribution function of a random variable $X$ is $F(x)=ℙ[X \leq x]=𝔼[\mathbb{1}\lbrace X \leq x\rbrace]$. Given a sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ of observations from $F$, the method of moments estimator for $F(x)$ is the fraction of observations less than or equal to $x$.

$$
    F _ {n}(x)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq x\right\rbrace . \qquad (11.3)
$$

The function $F _ {n}(x)$ is called the **empirical distribution function** (EDF).

For any sample, the EDF is a valid distribution function. (It is non-decreasing, right-continuous, and limits to 0 and 1.) It is the discrete distribution which puts probability mass ${1} / n$ on each observation. It is a nonparametric estimator, as it uses no prior information about the distribution function $F(x)$. Note that while $F(x)$ may be either discrete or continuous, $F _ {n}(x)$ is by construction a step function.

The distribution function of a random vector $X \in ℝ^{m}$ is $F(x)=ℙ[X \leq x]=𝔼[\mathbb{1}\lbrace X \leq x\rbrace]$, where the inequality applies to all elements of the vector. The EDF for a sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ is

$$
    F _ {n}(x)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq x\right\rbrace .
$$

As for scalar variables, the multivariate EDF is a valid distribution function, and is the probability distribution which puts probability mass ${1} / n$ at each observation.

**Note (addendum).** Mathematical completion: For every sample realization $(X _ {1}, \dots, X _ {n}) \in (ℝ^{m})^{n}$, $F _ {n}(x) = P _ {n}(\prod _ {j=1}^{m}(-\infty, x _ {j}])$ is the CDF of the empirical probability measure $P _ {n} = \frac{1}{n}\sum _ {i=1}^{n}\delta _ {X _ {i}}$ (assigning mass $k/n$ to a point repeated $k$ times; cf. `Definition (18.3 empirical distribution function)`): (i) if $x \le y$ coordinatewise then $\mathbb{1}\lbrace X _ {i} \le x\rbrace \le \mathbb{1}\lbrace X _ {i} \le y\rbrace$ for each $i$, so $F _ {n}(x) \le F _ {n}(y)$; (ii) if $y^{(r)} \downarrow x$ coordinatewise then $\bigcap _ {r=1}^{\infty}\prod _ {j=1}^{m}(-\infty, y _ {j}^{(r)}] = \prod _ {j=1}^{m}(-\infty, x _ {j}]$, so $\mathbb{1}\lbrace X _ {i} \le y^{(r)}\rbrace \downarrow \mathbb{1}\lbrace X _ {i} \le x\rbrace$ and $F _ {n}(y^{(r)}) \downarrow F _ {n}(x)$ (coordinatewise right-continuity); (iii) since $\max _ {1 \le i \le n}\Vert X _ {i}\Vert _ {\infty} \lt \infty$, $F _ {n}(x) = 1$ once $\min _ {j}x _ {j} \ge \max _ {i}\Vert X _ {i}\Vert _ {\infty}$ and $F _ {n}(x) = 0$ once $\min _ {j}(x _ {j} - X _ {ij}) \lt 0$ for all $i$, with nonnegative rectangle mass $P _ {n}(\prod _ {j=1}^{m}(a _ {j}, b _ {j}]) \ge 0$. When $X _ {1}, \dots, X _ {n} \stackrel{\text{i.i.d.}}{\sim} F$, $n F _ {n}(x) \sim \mathop{\mathrm{Binomial}}\nolimits(n, F(x))$ (`Result (3.4 binomial moments)`) for each $x \in ℝ^{m}$, giving exact finite-sample unbiasedness $𝔼[F _ {n}(x)] = F(x)$ (and UMVUE optimality over all distributions by Theorem 11.2; cf. van der Vaart (1998, Example 25.24)), variance $\mathop{\mathrm{var}}\nolimits[F _ {n}(x)] = n^{-1}F(x)(1 - F(x))$, and covariance $\mathop{\mathrm{cov}}\nolimits(F _ {n}(x), F _ {n}(y)) = n^{-1}(F(x \wedge y) - F(x)F(y))$ where $(x \wedge y) _ {j} = \min(x _ {j}, y _ {j})$.

**Note.** Section 11.12 Empirical Distribution Function. Source passage: Ch_11/Ch_11.md, lines 875-891; manuscript p. 241.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
