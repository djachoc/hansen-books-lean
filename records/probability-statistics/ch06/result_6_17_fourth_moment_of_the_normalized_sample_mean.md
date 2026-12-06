[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.17 fourth moment of the normalized sample mean)

**Depends on:** Definition (6.17 normalized sample mean), Definition 6.1, Definition (2.24 cumulants)

**Regime.** i.i.d. observations centered at zero, using the fourth central moment.

**Delivers.** Exact fourth moment and its fourth-cumulant correction.

**Statement.**
Thus

$$
    𝔼\left[Z _ {n}^{4}\right]=\frac{\mu _ {4}}{n}+3 \sigma^{4}\left(\frac{n-1}{n}\right)=3 \sigma^{4}+\frac{\kappa _ {4}}{n} \qquad (6.3)
$$

where $\kappa _ {4}=\mu _ {4}-3 \sigma^{4}$ is the $4^{t h}$ cumulant of the distribution of $X$ (see Section 2.24 for the definition of the cumulants). Recall that the fourth central moment of $\mathrm{Z} \sim \mathrm{N}\left(0, \sigma^{2}\right)$ is $3 \sigma^{4}$. Thus the fourth moment of $Z _ {n}$ is close to that of the normal distribution, with a deviation depending on the fourth cumulant of $X$.

**Proof.**
The fourth moment of $Z _ {n}$ (again assuming $\mu=0$ ) is

$$
    𝔼\left[Z _ {n}^{4}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} \sum _ {k=1}^{n} \sum _ {\ell=1}^{n} 𝔼\left[X _ {i} X _ {j} X _ {k} X _ {\ell}\right] .
$$

Note that

$$
    𝔼\left[X _ {i} X _ {j} X _ {k} X _ {\ell}\right]=\left\lbrace\begin{array}{cc}
    𝔼\left[X _ {i}^{4}\right]=\mu _ {4} & \text { if } i=j=k=\ell,(n \text { instances }) \cr
    𝔼\left[X _ {i}^{2}\right] 𝔼\left[X _ {k}^{2}\right]=\sigma^{4} & \text { if } i=j \neq k=\ell,(n(n-1) \text { instances }) \cr
    𝔼\left[X _ {i}^{2}\right] 𝔼\left[X _ {j}^{2}\right]=\sigma^{4} & \text { if } i=k \neq j=\ell,(n(n-1) \text { instances }) \cr
    𝔼\left[X _ {i}^{2}\right] 𝔼\left[X _ {j}^{2}\right]=\sigma^{4} & \text { if } i=\ell \neq j=k,(n(n-1) \text { instances }) \cr
    0 & \text { otherwise. }
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and i.i.d. observations with sharp moment threshold $𝔼[X^{4}] \lt \infty$ (ensuring $\vert Y _ {i}Y _ {j}Y _ {k}Y _ {\ell}\vert \le \frac{1}{4}(\vert Y _ {i}\vert^{4} + \vert Y _ {j}\vert^{4} + \vert Y _ {k}\vert^{4} + \vert Y _ {\ell}\vert^{4}) \in L^{1}(ℙ)$ for $Y _ {i} = X _ {i} - \mu$). Partitioning all $n^{4}$ quadruples $(i, j, k, \ell) \in \lbrace1, \dots, n\rbrace^{4}$ by index-coincidence pattern and applying Bass (2024, Theorem 21.10) yields: $n$ all-equal quadruples ($i = j = k = \ell$) giving $\mu _ {4}$; ${3}n(n - 1)$ paired ${\lbrace2, 2\rbrace}$-quadruples ($i = j \ne k = \ell$, $i = k \ne j = \ell$, $i = \ell \ne j = k$) giving $𝔼[Y _ {a}^{2}]𝔼[Y _ {b}^{2}] = \sigma^{4}$; ${4}n(n - 1)$ ${\lbrace3, 1\rbrace}$-quadruples giving $𝔼[Y _ {a}^{3}]𝔼[Y _ {b}] = 0$; ${6}n(n - 1)(n - 2)$ ${\lbrace2, 1, 1\rbrace}$-quadruples giving $𝔼[Y _ {a}^{2}]𝔼[Y _ {b}]𝔼[Y _ {c}] = 0$; and $n(n - 1)(n - 2)(n - 3)$ all-distinct ${\lbrace1, 1, 1, 1\rbrace}$-quadruples giving ${0}$ (total $n + 7n(n - 1) + 6n(n - 1)(n - 2) + n(n - 1)(n - 2)(n - 3) = n^{4}$). Dividing $n\mu _ {4} + 3n(n - 1)\sigma^{4}$ by $n^{2}$ yields (6.3) with $\kappa _ {4} = \mu _ {4} - 3\sigma^{4}$ (`Result (2.24 cumulants and central moments)`).

**Note.** The four-index expansion separates the all-equal and the three paired-index configurations. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 694-700; proof lines 676-692; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L220-L413)
