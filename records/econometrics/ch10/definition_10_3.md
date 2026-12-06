[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition 10.3

**Depends on:** none

**Statement.**
**Definition 10.3** A confidence set $C$ for $\theta$ is $k^{t h}$-order accurate if

$$
    ℙ[\theta \in C]=1-\alpha+O\left(n^{-k / 2}\right) .
$$

**Note (addendum).** Mathematical completion: In Hall (1992, Section 3.4), an interval or test is called *first-order accurate* (or consistent) if its coverage/rejection probability error is $o(1)$ (typically $O(n^{-1/2})$ for one-sided and $O(n^{-1})$ for equal-tailed two-sided asymptotic normal intervals) and *second-order accurate* if its one-sided coverage error is $O(n^{-1})$ (hence $o(n^{-1/2}){}$), matching `Definition 10.3`.

**Note.** Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1155-1159; manuscript p. 286.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)
