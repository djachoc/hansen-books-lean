[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.22 local alternatives)

**Depends on:** Definition (9.1 point hypothesis)

**Statement.**
The standard asymptotic method for power analysis uses what are called **local alternatives**. This is similar to our analysis of restriction estimation under misspecification (Section 8.13). The technique is to index the parameter by sample size so that the asymptotic distribution of the statistic is continuous in a localizing parameter. In this section we consider t-tests on real-valued parameters and in the next section Wald tests. Specifically, we consider parameter vectors $\beta _ {n}$ which are indexed by sample size $n$ and satisfy the real-valued relationship

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

where the scalar $h$ is called a **localizing parameter**. We index $\beta _ {n}$ and $\theta _ {n}$ by sample size to indicate their dependence on $n$. The way to think of (9.17) is that the true value of the parameters are $\beta _ {n}$ and $\theta _ {n}$. The parameter $\theta _ {n}$ is close to the hypothesized value $\theta _ {0}$, with deviation $n^{-1 / 2} h$.

The specification (9.17) states that for any fixed $h, \theta _ {n}$ approaches $\theta _ {0}$ as $n$ gets large. Thus $\theta _ {n}$ is "close" or "local" to $\theta _ {0}$. The concept of a localizing sequence (9.17) might seem odd since in the actual world the sample size cannot mechanically affect the value of the parameter. Thus (9.17) should not be interpreted literally. Instead, it should be interpreted as a technical device which allows the asymptotic distribution to be continuous in the alternative hypothesis.

**Note (addendum).** Mathematical completion: Indexing $\beta _ {n}$ by sample size $n$ means the observations $\lbrace(Y _ {n,i}, X _ {n,i})\rbrace _ {i=1}^{n}$ form a row-wise i.i.d. **triangular array** governed by a sequence of probability measures $\lbrace ℙ _ {n}\rbrace _ {n \ge 1}$ (`Definition (8.13 local misspecification)`). Existence of $\beta _ {n} \in ℝ^{k}$ solving $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ for all large $n$ follows from `Assumption 7.3`: if $r \in C^{1}(U)$ on an open neighborhood $U$ of $\beta _ {0} \in B _ {0}$ ($r(\beta _ {0}) = \theta _ {0}$) with $𝑹 := \nabla r(\beta _ {0}) \neq 𝟎$, the Implicit Function Theorem applied to $\phi(t, \delta) := r(\beta _ {0} + \delta 𝑹/\Vert 𝑹\Vert^{2}) - \theta _ {0} - th$ at $(0, 0)$ ($\frac{\partial\phi}{\partial\delta}(0, 0) = 1$) produces a smooth path $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ ($d = h𝑹/\Vert 𝑹\Vert^{2}$) satisfying $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ exactly for all large $n$. The Pitman (1949) $n^{-1/2}$ scaling is the unique critical rate for $\sqrt{n}$-consistent tests: if $\theta _ {n} - \theta _ {0} = a _ {n}h$ ($h \neq 0$) with $\sqrt{n}a _ {n} \to 0$, asymptotic rejection collapses to $\alpha$, whereas if $\sqrt{n}a _ {n} \to +\infty$, asymptotic rejection converges to ${1}$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 927-935; manuscript p. 246-247.

**Note (references).** (1) Pitman, E. J. G. (1949): *Notes on Non-Parametric Statistical Inference*, mimeographed lecture notes, Columbia University. · No DOI, ISBN or JSTOR identifier found.
