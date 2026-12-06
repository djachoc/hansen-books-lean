[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (Section 2.19 Illustrations of Best Linear Predictor)

**Depends on:** Definition 2.5, Definition (2.15 linear CEF model)

**Statement.**
We illustrate the best linear predictor (projection) using three log wage equations introduced in earlier sections.

For our first example, we consider a model with the two dummy variables for gender and race similar to Table 2.1. As we learned in Section 2.17, the entries in this table can be equivalently expressed by a linear CEF. For simplicity, let's consider the CEF of $\log(\mathit{wage})$ as a function of *Black* and *female*.

$$
    𝔼[\log (\mathit{wage}) \mid \mathit{Black},\mathit{female}]=-0.20 \mathit{Black}-0.24 \mathit{female}+0.10 \mathit{Black} \times \mathit{female}+3.06 . \qquad (2.34)
$$

This is a CEF as the variables are binary and all interactions are included.

Now consider a simpler model omitting the interaction effect. This is the linear projection on the variables *Black* and *female*

$$
    𝒫[\log (\mathit{wage}) \mid \mathit{Black},\mathit{female}]=-0.15 \mathit{Black}-0.23 \mathit{female}+3.06 . \qquad (2.35)
$$

What is the difference? The full CEF (2.34) shows that the race gap is differentiated by gender: it is 20\% for Black men (relative to non-Black men) and 10\% for Black women (relative to non-Black women). The projection model (2.35) simplifies this analysis, calculating an average 15\% wage gap for Black wage earners, ignoring the role of gender. Notice that this is despite the fact that *gender* is included in (2.35).

*[Figure 2.6: image not reproduced; see manuscript p. 39.]*

(a) Projections onto Education

(b) Projections onto Experience
Figure 2.6: Projections of Log Wage onto Education and Experience

For our second example we consider the CEF of log wages as a function of years of education for white men which was illustrated in Figure 2.3 and is repeated in Figure 2.6(a). Superimposed on the figure are two projections. The first (given by the dashed line) is the linear projection of log wages on years of education

$$
    𝒫[\log (\mathit{wage}) \mid \mathit{education}]=0.11 \mathit{education}+1.5 .
$$

This simple equation indicates an average 11\% increase in wages for every year of education. An inspection of the Figure shows that this approximation works well for $\mathit{education}\geq 9$, but under-predicts for individuals with lower levels of education. To correct this imbalance we use a linear spline equation which allows different rates of return above and below 9 years of education:

$$
    \begin{aligned}
    & 𝒫[\log (\mathit{wage}) \mid \mathit{education},(\mathit{education}-9) \times \mathbb{1}\lbrace\mathit{education}\gt9\rbrace] \cr
    & =0.02 \mathit{education}+0.10 \times(\mathit{education}-9) \times \mathbb{1}\lbrace\mathit{education}\gt9\rbrace+2.3 .
    \end{aligned}
$$

This equation is displayed in Figure 2.6(a) using the solid line, and appears to fit much better. It indicates a 2\% increase in mean wages for every year of education below 9, and a 12\% increase in mean wages for every year of education above 9. It is still an approximation to the conditional mean but it appears to be fairly reasonable.

For our third example we take the CEF of log wages as a function of years of experience for white men with 12 years of education, which was illustrated in Figure 2.4 and is repeated as the solid line in Figure 2.6(b). Superimposed on the figure are two projections. The first (given by the dot-dashed line) is the linear projection on experience

$$
    𝒫[\log (\mathit{wage}) \mid \mathit{experience}]=0.011 \mathit{experience}+2.5
$$

and the second (given by the dashed line) is the linear projection on experience and its square

$$
    𝒫[\log (\mathit{wage}) \mid \mathit{experience}]=0.046 \mathit{experience}-0.0007 \mathit{experience}^{2}+2.3 .
$$

It is fairly clear from an examination of Figure 2.6(b) that the first linear projection is a poor approximation. It over-predicts wages for young and old workers, under-predicts for the rest, and misses the strong downturn in expected wages for older wage-earners. The second projection fits much better. We can call this equation a **quadratic projection** because the function is quadratic in *experience*.

**Note (addendum).** Mathematical completion: Three analytical points clarify the three empirical projections: (1) *Omitted interaction in (2.34) vs (2.35)*: By `Result (2.24 omitted variable bias)`, omitting $X _ {3} := \mathit{Black} \times \mathit{female}$ (whose CEF slope in (2.34) is $\beta _ {3} = +0.10$) shifts the coefficient vector on $(\mathit{Black}, \mathit{female}, 1)^{\prime}$ by $\Gamma _ {12}\beta _ {3}$, where $\Gamma _ {12}$ projects $\mathit{Black} \times \mathit{female}$ linearly onto $(\mathit{Black}, \mathit{female}, 1)^{\prime}$, weighting the gender-specific race gaps ($-0.20$ for men, $-0.10$ for women) into $-0.15$. (2) *Continuity and kink of the linear spline*: Writing $s = \mathit{education}$ and $(s - 9) _ {+} := (s - 9)\mathbb{1}\lbrace s \gt 9\rbrace$, the spline $0.02s + 0.10(s - 9) _ {+} + 2.3$ is continuous at the knot $s = 9$ (both one-sided limits equal ${2.48}$) with piecewise-constant slope ${0.02}$ for $s \lt 9$ and ${0.02} + 0.10 = 0.12$ for $s \gt 9$ (non-differentiable at $s = 9$). (3) *Quadratic projection notation*: The display $𝒫[\log(\mathit{wage}) \mid \mathit{experience}] = 0.046\thinspace\mathit{experience} - 0.0007\thinspace\mathit{experience}^{2} + 2.3$ is shorthand for the linear projection $𝒫[\log(\mathit{wage}) \mid \mathit{experience},\thinspace \mathit{experience}^{2},\thinspace 1]$ onto the three-dimensional quadratic basis, attaining its concave maximum at $\mathit{experience}^{\ast} = \frac{0.046}{2 \times 0.0007} = \frac{230}{7} \approx 32.86$ years.

**Note.** Section 2.19 Illustrations of Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1191-1245; manuscript p. 38-40.
