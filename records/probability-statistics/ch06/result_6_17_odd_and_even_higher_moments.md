[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.17 odd and even higher moments)

**Depends on:** Result (6.17 cumulants of the normalized sample mean), Definition (6.17 normalized sample mean)

**Regime.** i.i.d. centered observations, using cumulants up to the moment order r.

**Delivers.** Powers of the sample size in the odd and even central moments.

**Statement.**
This technique can be used to calculate any non-negative integer moment of $Z _ {n}$.
For odd $r$ the moments take the form

$$
    𝔼\left[Z _ {n}^{r}\right]=\sum _ {j=0}^{(r-3) / 2} a _ {r j} n^{-1 / 2-j}
$$

and for even $r$

$$
    𝔼\left[Z _ {n}^{r}\right]=(r-1)!!\sigma^{2 r}+\sum _ {j=1}^{(r-2) / 2} b _ {r j} n^{-j}
$$

where $a _ {r j}$ and $b _ {r j}$ are the sum of constants multiplied by the products of cumulants whose indices sum to $r$. These are the exact (finite sample) moments of $Z _ {n}$. The centered moments of $\bar{X} _ {n}$ are found by rescaling.

**Proof.** Not proved in source.

**Note (printed slip).** The formula for even r prints its leading term as (r − 1)!!σ^(2r); read (r − 1)!!σ^r, which gives 3σ⁴ for r = 4 as in equation (6.3) and 15σ⁶ for r = 6 as in equation (6.5).

**Note (addendum).** Mathematical completion (omitted proof of `Result (6.17 odd and even higher moments)`): Assume $n \ge 1$, integer $r \ge 1$, and i.i.d. observations with sharp moment threshold $𝔼\vert X\vert^{r} \lt \infty$ (treating empty sums as ${0}$, so $r = 1$ gives $𝔼[Z _ {n}] = 0$ and $r = 2$ gives $𝔼[Z _ {n}^{2}] = 1!!\sigma^{2} = \sigma^{2}$). By `Result (6.17 cumulants of the normalized sample mean)` and Bass (2024, Proposition 21.43) (cf. Davidson (1994, Corollary 11.5)), $Z _ {n}$ has cumulants $\tilde{\kappa} _ {1} = 0$ and $\tilde{\kappa} _ {m} = \kappa _ {m}/n^{m/2-1}$ for $2 \le m \le r$, with $C^{r}$ Taylor expansion $\sum _ {m=0}^{r}𝔼[Z _ {n}^{m}]\frac{(it)^{m}}{m!} = \exp(\sum _ {\ell=2}^{r}\tilde{\kappa} _ {\ell}\frac{(it)^{\ell}}{\ell!}) + o(\vert t\vert^{r})$ as $t \to 0$. Expanding the exponential via Faà di Bruno's formula (complete exponential Bell polynomials) expresses $𝔼[Z _ {n}^{r}]$ as a sum over the set $\Pi _ {\ge 2}(r)$ of all partitions $\pi$ of $\lbrace1, \dots, r\rbrace$ into blocks $B$ of size $\vert B\vert \ge 2$ (partitions containing singletons vanish because $\tilde{\kappa} _ {1} = 0$): $𝔼[Z _ {n}^{r}] = \sum _ {\pi \in \Pi _ {\ge 2}(r)}\prod _ {B \in \pi}\tilde{\kappa} _ {\vert B\vert} = \sum _ {\pi \in \Pi _ {\ge 2}(r)}\prod _ {B \in \pi}(\kappa _ {\vert B\vert}n^{1-\vert B\vert/2}) = \sum _ {\pi \in \Pi _ {\ge 2}(r)}n^{\vert\pi\vert-r/2}\prod _ {B \in \pi}\kappa _ {\vert B\vert}$, since $\sum _ {B \in \pi}\vert B\vert = r$. Every $\pi \in \Pi _ {\ge 2}(r)$ with $m = \vert\pi\vert$ blocks satisfies $2m \le \sum _ {B \in \pi}\vert B\vert = r$ (and $m \ge 1$ for $r \ge 2$). If $r \ge 3$ is odd, $2m \le r$ forces $1 \le m \le (r - 1)/2$; indexing by $j = (r - 1)/2 - m \in \lbrace0, \dots, (r - 3)/2\rbrace$ gives $m - r/2 = -1/2 - j$, proving $𝔼[Z _ {n}^{r}] = \sum _ {j=0}^{(r-3)/2}a _ {rj}n^{-1/2-j}$ with $a _ {rj} = \sum _ {\pi \in \Pi _ {\ge 2}(r),\thinspace \vert\pi\vert=(r-1)/2-j}\prod _ {B \in \pi}\kappa _ {\vert B\vert}$. If $r \ge 2$ is even, $1 \le m \le r/2$; at the maximal block count $m = r/2$, ${2}m = r$ forces every block of $\pi$ to be a pair ($\vert B\vert = 2$), and since $\lbrace1, \dots, r\rbrace$ has exactly $\frac{r!}{2^{r/2}(r/2)!} = (r - 1)!!$ pair partitions (`Result (A.3 double factorial identities)`) each contributing $n^{0}\kappa _ {2}^{r/2} = \sigma^{r}$, the $m = r/2$ term equals $(r - 1)!!\sigma^{r}$ (matching the corrected printed slip and the Gaussian even moment in Theorem 5.6), while indexing $1 \le m \le r/2 - 1$ by $j = r/2 - m \in \lbrace1, \dots, (r - 2)/2\rbrace$ gives $m - r/2 = -j$ and $\sum _ {j=1}^{(r-2)/2}b _ {rj}n^{-j}$ with $b _ {rj} = \sum _ {\pi \in \Pi _ {\ge 2}(r),\thinspace \vert\pi\vert=r/2-j}\prod _ {B \in \pi}\kappa _ {\vert B\vert}$. Finally, $\bar{X} _ {n} - \mu = n^{-1/2}Z _ {n}$ yields $𝔼[(\bar{X} _ {n} - \mu)^{r}] = n^{-r/2}𝔼[Z _ {n}^{r}]$.

**Note.** The coefficients are described in terms of products of the cumulants introduced in Section 2.24. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 726-739; manuscript p. 144.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L892-L1116)
