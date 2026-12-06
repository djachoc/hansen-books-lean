[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.8 Example 4)

**Depends on:** Definition 4.7

**Statement.**
**Example 4**: Wages \& Education. In Figure 2.2(b) we displayed the distribution of education for the population of U.S. wage earners using ten categories. Each category is a sub-population of the entirety of wage earners, and for each of these sub-populations there is a distribution of wages. These conditional distribution functions $F(y \mid x)$ are displayed in Figure 4.8 for four groups, education $(x)$ equalling 12, 16, 18, and 20, which correspond to high school degree, college degree, master's degree, and professional/PhD degree. The difference between the distribution functions is large and striking. The distributions shift uniformly to the right with each increase in education level. The largest shifts are between the distributions of those with high school and college degrees, and between those with master's and professional degrees.

*[Figure 4.8: image not reproduced; see manuscript p. 85.]*
Figure 4.8: Conditional Distribution of Hourly Wages Given Education

**Note (addendum).** Mathematical completion: Formally, the statement that $F(y \mid x)$ shifts uniformly to the right as education $x$ increases expresses *first-order stochastic dominance*: $F _ {Y \mid X}(y \mid x _ {2}) \le F _ {Y \mid X}(y \mid x _ {1})$ for all $y \in ℝ$ whenever $x _ {1} \lt x _ {2}$ (equivalently $ℙ[Y \gt y \mid X = x _ {2}] \ge ℙ[Y \gt y \mid X = x _ {1}]$ for all $y \in ℝ$), which by layer-cake integration (Bass (2024, Proposition 21.4)) implies $𝔼[u(Y) \mid X = x _ {2}] \ge 𝔼[u(Y) \mid X = x _ {1}]$ for every weakly increasing function $u : ℝ \to ℝ$ with finite conditional expectations (in particular $𝔼[Y \mid X = x _ {2}] \ge 𝔼[Y \mid X = x _ {1}]$ in `Example (4.14 Example 4 continued)`).

**Note.** Section 4.8 Conditional Distribution for Discrete $X$. Source passage: Ch_04/Ch_04.md, lines 353-353, 365-366; manuscript p. 84-85.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
