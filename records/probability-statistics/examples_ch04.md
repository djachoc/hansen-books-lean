<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch04.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 47 entries (47 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (4.2 two coin flips)

**Depends on:** Definition 4.1

**Statement.**
To illustrate, Figure 4.1 illustrates a mapping from the two coin flip sample space to $ℝ^{2}$, with TT mapped to (0,0), TH mapped to (0,1), HT mapped to (1,0) and HH mapped to (1,1).

*[Figure 4.1: image not reproduced; see manuscript p. 74.]*
Figure 4.1: Two Coin Flip Sample Space

**Note.** Figure 4.1 appears on manuscript p. 74; the illustration text begins in Section 4.2. Section 4.2 Bivariate Random Variables. Source passage: Ch_04/Ch_04.md, lines 20-20, 11-12; manuscript p. 74-75.

---

### Example (4.2 wage and experience outcomes)

**Depends on:** Definition 4.1

**Statement.**
*[Figure 4.2: image not reproduced; see manuscript p. 75.]*
Figure 4.2: Bivariate Random Variables

For a real-world example consider the bivariate pair (wage, work experience). We are interested in how wages vary with experience, and therefore in their joint distribution. The mapping is illustrated by Figure 4.2. The ellipse is the sample space with random outcomes $a, b, c, d, e$. (You can think of outcomes as individual wage-earners at a point in time.) The graph is the positive orthant in $ℝ^{2}$ representing the bivariate pairs (wage, work experience). The arrows depict the mapping. Each outcome is a point in the sample space. Each outcome is mapped to a point in $ℝ^{2}$. The latter are a pair of random variables (wage and experience). Their values are marked on the plot, with wage measured in dollars per hour and experience in years.

**Note.** Section 4.2 Bivariate Random Variables. Source passage: Ch_04/Ch_04.md, lines 22-25; manuscript p. 75.

---

### Example (4.3 joint wage and experience distribution)

**Depends on:** Definition 4.2, Result (4.3 joint distribution bounds and monotonicity)

**Statement.**
*[Figure 4.3: image not reproduced; see manuscript p. 76.]*
Figure 4.3: Bivariate Distribution of Experience and Wages

To illustrate with a real-world example, Figure 4.3 displays the bivariate joint distribution ${ }^{1}$ of hourly wages and work experience. Wages are plotted from &#8203;\$0 to &#8203;\$60, and experience from 0 to 50 years. The joint distribution function increases from 0 at the origin to near one in the upper-right corner. The function is increasing in each argument. To interpret the plot, fix the value of one variable and trace out the curve with respect to the other variable. For example, fix experience at 30 and then trace out the plot with respect to wages. You see that the function steeply slopes up between &#8203;\$14 and &#8203;\$24 and then flattens out. Alternatively fix hourly wages at &#8203;\$30 and trace the function with respect to experience. In this case the function has a steady slope up to about 40 years and then flattens.

*[Figure 4.4: image not reproduced; see manuscript p. 77.]*
Figure 4.4: Bivariate Joint Distribution Calculation

Figure 4.4 illustrates how the joint distribution function is calculated for a given $(x, y)$. The event $\lbrace X \leq$ $x, Y \leq y\rbrace$ occurs if the pair $(X, Y)$ lies in the shaded region (the region to the lower-left of the point $(x, y)$ ). The distribution function is the probability of this event. In our empirical example, if $(x, y)=(30,30)$ then the calculation is the joint probability that wages are less than or equal to &#8203;\$30 and experience is less than or equal to 30 years. It is difficult to read this number from the plot in Figure 4.3 but it equals 0.58. This means that 58\% of wage earners satisfy these conditions.

**Note.** The footnote specifies the population as wage earners in the United States in 2009. Section 4.3 Bivariate Distribution Functions. Source passage: Ch_04/Ch_04.md, lines 39-47; manuscript p. 76-77.

---

### Example (4.3 wage and experience rectangle)

**Depends on:** Result (4.3 rectangle probability from the joint distribution)

**Statement.**
The shaded region is the set $\lbrace a\lt x \leq b, c\lt y \leq d\rbrace$. The probability that ( $X, Y$ ) is in the set is the joint probability that $X$ is in $(a, b]$ and $Y$ is in $(c, d]$, and can be calculated from the distribution function evaluated at the four corners. For example

$$
    \begin{aligned}
    ℙ[10\lt\text { wage } \leq 20,10\lt\text { experience } \leq 20] & =F(20,20)-F(20,10)-F(10,20)+F(10,10) \cr
    & =0.265-0.131-0.073+0.042 \cr
    & =0.103 .
    \end{aligned}
$$

Thus about 10\% of wage earners satisfy these conditions.

*[Figure 4.5: image not reproduced; see manuscript p. 78.]*
Figure 4.5: Probability and Distribution Functions

**Note (addendum).** Mathematical completion: Evaluating `Result (4.3 rectangle probability from the joint distribution)` at $(a, b) = (10, 20)$ and $(c, d) = (10, 20)$ gives ${0.265} - 0.131 - 0.073 + 0.042 = 0.103$ exactly; note that because survey work experience is reported in integer years with positive point masses, the half-open inclusions $10 \lt \mathit{wage} \le 20$ and $10 \lt \mathit{experience} \le 20$ exclude the boundary lines $\lbrace\mathit{wage} = 10\rbrace$ and $\lbrace\mathit{experience} = 10\rbrace$ while including ${20}$.

**Note.** Section 4.3 Bivariate Distribution Functions. Source passage: Ch_04/Ch_04.md, lines 58-71; manuscript p. 77-78.

---

### Example (4.4 Example 1)

**Depends on:** Definition (4.4 joint probability mass function)

**Statement.**
**Example 1**: A pizza restaurant caters to students. Each customer purchases either one or two slices of pizza and either one or two drinks during their meal. Let $X$ be the number of pizza slices purchased, and $Y$ be the number of drinks. The joint probability mass function is

$$
    \begin{aligned}
    & \pi _ {11}=ℙ[X=1, Y=1]=0.4 \cr
    & \pi _ {12}=ℙ[X=1, Y=2]=0.1 \cr
    & \pi _ {21}=ℙ[X=2, Y=1]=0.2 \cr
    & \pi _ {22}=ℙ[X=2, Y=2]=0.3 .
    \end{aligned}
$$

This is a valid probability function since all probabilities are non-negative and the four probabilities sum to one.

**Note (addendum).** Mathematical completion: Each cell mass on $𝒮 = \lbrace1, 2\rbrace \times \lbrace1, 2\rbrace$ is nonnegative and $\sum _ {i=1}^{2}\sum _ {j=1}^{2} \pi _ {ij} = 0.4 + 0.1 + 0.2 + 0.3 = 1$, confirming a valid joint PMF (`Definition (4.4 joint probability mass function)`).

**Note.** Section 4.4 Probability Mass Function. Source passage: Ch_04/Ch_04.md, lines 80-91; manuscript p. 78.

---

### Example (4.5 Example 2)

**Depends on:** Definition 4.3, Result (4.5 properties of joint densities)

**Statement.**
**Example 2**: $(X, Y)$ are continuously distributed on $ℝ _ {+}^{2}$ with joint density

$$
    f(x, y)=\frac{1}{4}(x+y) x y \exp (-x-y) .
$$

The joint density is displayed in Figure 4.6. We now verify that this is a valid density by checking that it integrates to one. The integral is

$$
    \begin{aligned}
    \int _ {0}^{\infty} \int _ {0}^{\infty} f(x, y) d x d y & =\int _ {0}^{\infty} \int _ {0}^{\infty} \frac{1}{4}(x+y) \exp (-x-y) d x d y \cr
    & =\frac{1}{4}\left(\int _ {0}^{\infty} \mkern0mu \int _ {0}^{\infty} x^{2} y \exp (-x-y) d x d y+\int _ {0}^{\infty} \mkern0mu \int _ {0}^{\infty} x y^{2} \exp (-x-y) d x d y\right) \cr
    & =\frac{1}{4}\left(\int _ {0}^{\infty} y \exp (-y) d y \int _ {0}^{\infty} x^{2} \exp (-x) d x+\int _ {0}^{\infty} y^{2} \exp (-y) d y \int _ {0}^{\infty} x \exp (-x) d x\right) \cr
    & =1 .
    \end{aligned}
$$

Thus $f(x, y)$ is a valid density.

*[Figure 4.6: image not reproduced; see manuscript p. 79.]*
Figure 4.6: Joint Density

**Note (printed slip).** In the normalization display, the first row prints (1/4)(x + y) exp(−x − y) without the factor xy from f(x, y), which is restored in the second row.

**Note (addendum).** Mathematical completion: Implicitly $f(x, y) = 0$ outside $ℝ _ {+}^{2} = [0, \infty)^{2}$, and on $ℝ _ {+}^{2}$ we have $x \ge 0, y \ge 0, \exp(-x - y) \gt 0$, so $f(x, y) \ge 0$ everywhere on $ℝ^{2}$. Because the nonnegative integrands $x^{2} y e^{-x} e^{-y}$ and $x y^{2} e^{-x} e^{-y}$ are Borel-measurable on $[0, \infty)^{2}$, Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) justifies splitting and factoring the improper double integrals into one-dimensional Gamma integrals $\int _ {0}^{\infty} u^{k} e^{-u}\thinspace du = \Gamma(k + 1) = k!$ (`Theorem A.28`: ${1}! = 1$ for $k = 1$ and ${2}! = 2$ for $k = 2$), giving $\frac{1}{4}(1 \cdot 2 + 2 \cdot 1) = 1$.

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 108-128; manuscript p. 79-80.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Example (4.5 unit square probability)

**Depends on:** Result (4.5 probabilities from the joint density)

**Statement.**
As an example, take the density $f(x, y)=1$ for $0 \leq x, y \leq 1$. We calculate the probability that $X \leq 1 / 2$ and $Y \leq 1 / 2$. It is

$$
    \begin{aligned}
    ℙ[X \leq 1 / 2, Y \leq 1 / 2] & =\int _ {0}^{1 / 2} \int _ {0}^{1 / 2} f(x, y) d x d y \cr
    & =\int _ {0}^{1 / 2} d x \int _ {0}^{1 / 2} d y \cr
    & =\frac{1}{4} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Extending $f(x, y) = \mathbb{1} _ {[0, 1]^{2}}(x, y)$ by zero outside $[0, 1]^{2}$ reduces $\int _ {-\infty}^{1/2}\int _ {-\infty}^{1/2} f(x, y)\thinspace dx\thinspace dy$ to $\int _ {0}^{1/2}\int _ {0}^{1/2} 1\thinspace dx\thinspace dy = 1/4$ (with strict vs weak boundary inequalities immaterial since line segments have $\lambda _ {2}$-measure zero). Note also that $F(x, y) = \min(1, \max(0, x))\min(1, \max(0, y))$ fails to be differentiable along the boundary of $[0, 1]^{2}$, illustrating that `Definition 4.3` holds $\lambda _ {2}$-almost everywhere.

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 151-159; manuscript p. 80.

---

### Example (4.5 Example 3)

**Depends on:** Definition 4.3

**Statement.**
**Example 3**: (Wages \& Experience). Figure 4.7 displays the bivariate joint probability density of hourly wages and work experience corresponding to the joint distribution from Figure 4.4. Wages are plotted from &#8203;\$0 to &#8203;\$60 and experience from 0 to 50 years. Reading bivariate density plots takes some practice. To start, pick some experience level, say 10 years, and trace out the shape of the density function in wages. You see that the density is bell-shaped with its peak around &#8203;\$15. The shape is similar to the univariate plot for wages from Figure 2.7.

*[Figure 4.7: image not reproduced; see manuscript p. 81.]*
Figure 4.7: Bivariate Density of Experience and Log Wages

**Note (printed slip).** The passage points to Figure 4.4 for the empirical joint distribution, which is plotted in Figure 4.3.

**Note (printed slip).** The Figure 4.7 caption says ‘Log Wages’ although the axis and accompanying text give wage in dollars.

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 161-164; manuscript p. 80-81.

---

### Example (4.6 Example 1 continued)

**Depends on:** Example (4.4 Example 1), Definition 4.4

**Statement.**
**Example 1**: (continued). The marginal probabilities are

$$
    \begin{aligned}
    & ℙ[X=1]=ℙ[X=1, Y=1]+ℙ[X=1, Y=2]=0.4+0.1=0.5 \cr
    & ℙ[X=2]=ℙ[X=2, Y=1]+ℙ[X=2, Y=2]=0.2+0.3=0.5
    \end{aligned}
$$

and

$$
    \begin{aligned}
    & ℙ[Y=1]=ℙ[X=1, Y=1]+ℙ[X=2, Y=1]=0.4+0.2=0.6 \cr
    & ℙ[Y=2]=ℙ[X=1, Y=2]+ℙ[X=2, Y=2]=0.1+0.3=0.4 .
    \end{aligned}
$$

Thus 50\% of the customers order one slice of pizza and 50\% order two slices. 60\% also order one drink, while 40\% order two drinks.

**Note.** Section 4.6 Marginal Distribution. Source passage: Ch_04/Ch_04.md, lines 210-228; manuscript p. 82.

---

### Example (4.6 Example 2 continued)

**Depends on:** Example (4.5 Example 2), Definition 4.5

**Statement.**
**Example 2**: (continued). The marginal density of $X$ is

$$
    \begin{aligned}
    f _ {X}(x) & =\int _ {0}^{\infty} \frac{1}{4}(x+y) x y \exp (-x-y) d y \cr
    & =\left(x^{2} \int _ {0}^{\infty} y \exp (-y) d y+x \int _ {0}^{\infty} y^{2} \exp (-y) d y\right) \frac{1}{4} \exp (-x) \cr
    & =\frac{x^{2}+2 x}{4} \exp (-x) .
    \end{aligned}
$$

for $x \geq 0$.

**Note (addendum).** Mathematical completion: Using $\int _ {0}^{\infty} y e^{-y}\thinspace dy = 1$ and $\int _ {0}^{\infty} y^{2} e^{-y}\thinspace dy = 2$ (`Theorem A.28`), the complete marginal density on $ℝ$ is $f _ {X}(x) = \frac{x^{2} + 2x}{4}\exp(-x)\mathbb{1}\lbrace x \ge 0\rbrace$ (vanishing for $x \lt 0$). Because $f(x, y) = f(y, x)$ is symmetric in $(x, y)$, $Y$ has the identical marginal density $f _ {Y}(y) = \frac{y^{2} + 2y}{4}\exp(-y)\mathbb{1}\lbrace y \ge 0\rbrace$, which is used directly in `Example (4.11 Example 2 continued)`.

**Note.** Section 4.6 Marginal Distribution. Source passage: Ch_04/Ch_04.md, lines 230-240; manuscript p. 82.

---

### Example (4.6 Example 3 continued)

**Depends on:** Example (4.5 Example 3), Definition 4.5

**Statement.**
**Example 3**: (continued). The marginal density of wages was displayed in Figure 2.8, and can be found from Figure 4.7 by integrating over experience. The marginal density for experience can be similarly found by integrating over wages.

**Note (printed slip).** The passage cites Figure 2.8 for the wage density. Figure 2.7 gives the wage density and Figure 2.8 the log-wage density.

**Note.** Section 4.6 Marginal Distribution. Source passage: Ch_04/Ch_04.md, lines 242-242; manuscript p. 82.

---

### Example (4.7 Example 1 continued)

**Depends on:** Example (4.6 Example 1 continued), Definition 4.6

**Statement.**
**Example 1**: (continued). We calculate that

$$
    \begin{aligned}
    & 𝔼[X]=1 \times 0.5+2 \times 0.5=1.5 \cr
    & 𝔼[Y]=1 \times 0.6+2 \times 0.4=1.4 .
    \end{aligned}
$$

This is the average number of pizza slices and drinks purchased per customer. The second moments are

$$
    \begin{aligned}
    & 𝔼\left[X^{2}\right]=1^{2} \times 0.5+2^{2} \times 0.5=2.5 \cr
    & 𝔼\left[Y^{2}\right]=1^{2} \times 0.6+2^{2} \times 0.4=2.2 .
    \end{aligned}
$$

The variances are

$$
    \begin{aligned}
    & \mathop{\mathrm{var}}\nolimits[X]=𝔼\left[X^{2}\right]-(𝔼[X])^{2}=2.5-1.5^{2}=0.25 \cr
    & \mathop{\mathrm{var}}\nolimits[Y]=𝔼\left[Y^{2}\right]-(𝔼[Y])^{2}=2.2-1.4^{2}=0.24 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In exact rationals via `Theorem 2.6`, $𝔼[X] = \frac{3}{2}$, $𝔼[X^{2}] = \frac{5}{2}$, $\mathop{\mathrm{var}}\nolimits[X] = \frac{5}{2} - \frac{9}{4} = \frac{1}{4} = 0.25$, and $𝔼[Y] = \frac{7}{5}$, $𝔼[Y^{2}] = \frac{11}{5}$, $\mathop{\mathrm{var}}\nolimits[Y] = \frac{11}{5} - \frac{49}{25} = \frac{6}{25} = 0.24$.

**Note.** Section 4.7 Bivariate Expectation. Source passage: Ch_04/Ch_04.md, lines 272-297; manuscript p. 83.

---

### Example (4.7 Example 2 continued)

**Depends on:** Example (4.6 Example 2 continued), Result (4.7 expectation using the marginal density)

**Statement.**
**Example 2**: (continued). The expected value of $X$ is

$$
    \begin{aligned}
    𝔼[X] & =\int _ {0}^{\infty} x f _ {X}(x) d x \cr
    & =\int _ {0}^{\infty} x\left(\frac{x^{2}+2 x}{4}\right) \exp (-x) d x \cr
    & =\int _ {0}^{\infty} \frac{x^{3}}{4} \exp (-x) d x+\int _ {0}^{\infty} \frac{x^{2}}{2} \exp (-x) d x \cr
    & =\frac{5}{2} .
    \end{aligned}
$$

The second moment is

$$
    \begin{aligned}
    𝔼\left[X^{2}\right] & =\int _ {0}^{\infty} x^{2} f _ {X}(x) d x \cr
    & =\int _ {0}^{\infty} x^{2}\left(\frac{x^{2}+2 x}{4}\right) \exp (-x) d x \cr
    & =\int _ {0}^{\infty} \frac{x^{4}}{4} \exp (-x) d x+\int _ {0}^{\infty} \frac{x^{3}}{2} \exp (-x) d x \cr
    & =9 .
    \end{aligned}
$$

Its variance is

$$
    \mathop{\mathrm{var}}\nolimits[X]=𝔼\left[X^{2}\right]-(𝔼[X])^{2}=9-\left(\frac{5}{2}\right)^{2}=\frac{11}{4} .
$$

**Note (addendum).** Mathematical completion: Each integral evaluates via $\int _ {0}^{\infty} x^{k} e^{-x}\thinspace dx = k!$ (`Theorem A.28`: ${2}! = 2$, ${3}! = 6$, ${4}! = 24$), giving $𝔼[X] = \frac{6}{4} + \frac{2}{2} = \frac{5}{2}$, $𝔼[X^{2}] = \frac{24}{4} + \frac{6}{2} = 9$, and $\mathop{\mathrm{var}}\nolimits[X] = 9 - \frac{25}{4} = \frac{11}{4}$ (`Theorem 2.6`). By symmetry $f(x, y) = f(y, x)$, $Y$ has the same marginal law as $X$, so $𝔼[Y] = \frac{5}{2}$ and $\mathop{\mathrm{var}}\nolimits[Y] = \frac{11}{4}$ (used in `Example (4.12 Example 2 continued)` and `Example (4.15 Example 2 continued)`).

**Note.** Section 4.7 Bivariate Expectation. Source passage: Ch_04/Ch_04.md, lines 299-325; manuscript p. 83.

---

### Example (4.7 Examples 3 and 4 continued)

**Depends on:** Example (4.6 Example 3 continued), Example (4.8 Example 4)

**Statement.**
**Example 3 \& 4**: (continued). The means and variances of wages, experience, and experience are presented in the following chart.

Means and Variances

| &nbsp; | Mean | Variance |
| :--- | :--- | :--- |
| Hourly Wage | 23.90 | $20.7^{2}$ |
| Experience (Years) | 22.21 | $11.7^{2}$ |
| Education (Years) | 13.98 | $2.58^{2}$ |

**Note (printed slip).** The prose repeats ‘experience’ for the third variable. The third row is education.

**Note.** Section 4.7 Bivariate Expectation. Source passage: Ch_04/Ch_04.md, lines 327-335; manuscript p. 84.

---

### Example (4.8 wages by group)

**Depends on:** Definition 4.7

**Statement.**
Take the case where $Y$ is hourly wages and $X$ is a worker's gender. Then $F _ {Y \mid X}(y \mid x)$ specifies the distribution of wages separately for the sub-populations of men and women. If $X$ denotes years of education (measured discretely) then $F _ {Y \mid X}(y \mid x)$ specifies the distribution of wages separately for each education level.

**Note.** Section 4.8 Conditional Distribution for Discrete $X$. Source passage: Ch_04/Ch_04.md, lines 351-351; manuscript p. 84.

---

### Example (4.8 Example 4)

**Depends on:** Definition 4.7

**Statement.**
**Example 4**: Wages \& Education. In Figure 2.2(b) we displayed the distribution of education for the population of U.S. wage earners using ten categories. Each category is a sub-population of the entirety of wage earners, and for each of these sub-populations there is a distribution of wages. These conditional distribution functions $F(y \mid x)$ are displayed in Figure 4.8 for four groups, education $(x)$ equalling 12, 16, 18, and 20, which correspond to high school degree, college degree, master's degree, and professional/PhD degree. The difference between the distribution functions is large and striking. The distributions shift uniformly to the right with each increase in education level. The largest shifts are between the distributions of those with high school and college degrees, and between those with master's and professional degrees.

*[Figure 4.8: image not reproduced; see manuscript p. 85.]*
Figure 4.8: Conditional Distribution of Hourly Wages Given Education

**Note (addendum).** Mathematical completion: Formally, the statement that $F(y \mid x)$ shifts uniformly to the right as education $x$ increases expresses *first-order stochastic dominance*: $F _ {Y \mid X}(y \mid x _ {2}) \le F _ {Y \mid X}(y \mid x _ {1})$ for all $y \in ℝ$ whenever $x _ {1} \lt x _ {2}$ (equivalently $ℙ[Y \gt y \mid X = x _ {2}] \ge ℙ[Y \gt y \mid X = x _ {1}]$ for all $y \in ℝ$), which by layer-cake integration (Bass (2024, Proposition 21.4)) implies $𝔼[u(Y) \mid X = x _ {2}] \ge 𝔼[u(Y) \mid X = x _ {1}]$ for every weakly increasing function $u : ℝ \to ℝ$ with finite conditional expectations (in particular $𝔼[Y \mid X = x _ {2}] \ge 𝔼[Y \mid X = x _ {1}]$ in `Example (4.14 Example 4 continued)`).

**Note.** Section 4.8 Conditional Distribution for Discrete $X$. Source passage: Ch_04/Ch_04.md, lines 353-353, 365-366; manuscript p. 84-85.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Example (4.8 Example 4 continued)

**Depends on:** Example (4.8 Example 4), Definition 4.8

**Statement.**
**Example 4**: (continued). The conditional density functions $f(y \mid x)$ corresponding to the conditional distributions displayed in Figure 4.8 are displayed in Figure 4.9. By examining the density function it is easier to see where the probability mass is distributed. Compare the conditional densities for those with a high school $(x=12)$ and college $(x=16)$ degree. The latter density is shifted to the right and is more spread out. Thus college graduates have higher average wages but they are also more dispersed. While the conditional density for college graduates is substantially shifted to the right there is a considerable area of overlap between the density functions. Next compare the conditional densities of the college graduates and those with master's degrees $(x=18)$. The latter density is shifted to the right, but rather modestly. Thus these two densities are more similar than dissimilar. Now compare these conditional densities with the final density, that for the highest education level $(x=20)$. This conditional density function is substantially shifted to the right and substantially more dispersed.

*[Figure 4.9: image not reproduced; see manuscript p. 86.]*
Figure 4.9: Conditional Density of Hourly Wages Given Education

**Note.** Section 4.8 Conditional Distribution for Discrete $X$. Source passage: Ch_04/Ch_04.md, lines 368-368, 382-383; manuscript p. 85-86.

---

### Example (4.10 Example 2 continued)

**Depends on:** Example (4.5 Example 2), Example (4.6 Example 2 continued), Definition 4.9

**Statement.**
**Example 2**: (continued). The joint density was displayed in Figure 4.6. To visualize the conditional density select a value of $x$. Trace the shape of the joint density as a function of $y$. After re-normalization this is the conditional density function. As you vary $x$ you obtain different conditional density functions.

To explicitly calculate the conditional density we devide the joint density by the marginal density. We find

$$
    \begin{aligned}
    f _ {Y \mid X}(y \mid x) & =\frac{f(x, y)}{f _ {X}(x)} \cr
    & =\frac{\frac{1}{4}(x+y) x y \exp (-x-y)}{\frac{1}{4}\left(x^{2}+2 x\right) \exp (-x)} \cr
    & =\frac{\left(x y+y^{2}\right) \exp (-y)}{x+2} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $f _ {X}(x) = \frac{1}{4}(x^{2} + 2x)\exp(-x)\mathbb{1}\lbrace x \ge 0\rbrace$ vanishes for $x \le 0$ (in particular $f _ {X}(0) = 0$), `Definition 4.9` and cancellation of $x$ apply for $x \gt 0$, and the conditional density on all of $y \in ℝ$ must retain the support indicator $\mathbb{1}\lbrace y \ge 0\rbrace$: $f _ {Y \mid X}(y \mid x) = \frac{(xy + y^{2})\exp(-y)}{x + 2}\mathbb{1}\lbrace y \ge 0\rbrace$ for $x \gt 0$ (with continuous limit $\frac{1}{2}y^{2}\exp(-y)\mathbb{1}\lbrace y \ge 0\rbrace$ as $x \downarrow 0$).

**Note.** Section 4.10 Visualizing Conditional Densities. Source passage: Ch_04/Ch_04.md, lines 446-456; manuscript p. 87-88.

---

### Example (4.10 Example 3 continued)

**Depends on:** Example (4.5 Example 3), Example (4.6 Example 3 continued), Definition 4.9, Example (4.8 Example 4 continued)

**Statement.**
**Example 3**: (continued). The conditional density of wages given experience is calculated by taking the joint density in Figure 4.7 and dividing by the marginal density of experience. We do so at three levels of experience (0 years, 8 years, and 30 years). The resulting densities are displayed in Figure 4.10. The shapes of the three conditional densities are similar, but they shift to the right and spread out as experience increases. This means that the distribution of wages shifts upwards and widens as work experience increases.

*[Figure 4.10: image not reproduced; see manuscript p. 88.]*
Figure 4.10: Conditional Density of Wages Given Experience

If we compare the conditional densities in Figure 4.10 with those in Figure 4.9 we can see that the effect of education on wages is considerably stronger than the effect of experience.

**Note (printed slip).** The text gives the third experience level as 30 years, whereas the third curve in Figure 4.10 is labelled x=20.

**Note.** Section 4.10 Visualizing Conditional Densities. Source passage: Ch_04/Ch_04.md, lines 458-463; manuscript p. 88.

---

### Example (4.11 Example 1 continued)

**Depends on:** Example (4.4 Example 1), Example (4.6 Example 1 continued), Theorem 4.2

**Statement.**
**Example 1**: (continued). Are the number of pizza slices and drinks independent or dependent? To answer this we can check if the joint probabilities equal the product of the individual probabilities. Recall that

$$
    \begin{aligned}
    ℙ[X=1] & =0.5 \cr
    ℙ[Y=1] & =0.6 \cr
    ℙ[X=1, Y=1] & =0.4 .
    \end{aligned}
$$

Since

$$
    0.5 \times 0.6=0.3 \neq 0.4
$$

we conclude that $X$ and $Y$ are dependent.

**Note.** Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 604-620; manuscript p. 91.

---

### Example (4.11 Example 2 continued)

**Depends on:** Example (4.10 Example 2 continued), Example (4.6 Example 2 continued), Theorem 4.3, Theorem 4.2

**Statement.**
**Example 2**: (continued). $f _ {Y \mid X}(y \mid x)=\frac{\left(x y+y^{2}\right) \exp (-y)}{x+2}$ and $f _ {Y}(y)=\frac{1}{4}\left(y^{2}+2 y\right) \exp (-y)$. Since these are not equal we deduce that $X$ and $Y$ are not independent. Another way of seeing this is that $f(x, y)=$ $\frac{1}{4}(x+y) x y \exp (-x-y)$ cannot be factored.

**Note (addendum).** Mathematical completion: On $(0, \infty)^{2}$, subtracting the marginal density $f _ {Y}(y) = \frac{1}{4}(y^{2} + 2y)e^{-y}$ (obtained by symmetry from `Example (4.6 Example 2 continued)`) from $f _ {Y \mid X}(y \mid x)$ gives $f _ {Y \mid X}(y \mid x) - f _ {Y}(y) = \frac{y(2 - y)(x - 2)}{4(x + 2)}e^{-y}$, which is nonzero for all $x \ne 2$ and $y \ne 2$ (a set of full $\lambda _ {2}$-measure on $(0, \infty)^{2}$), confirming dependence under the $\lambda _ {2}$-a.e. criterion of `Theorem 4.2` and `Theorem 4.3`; equivalently, $\frac{\partial^{2}}{\partial x \partial y}\log f(x, y) = \frac{\partial^{2}}{\partial x \partial y}\log(x + y) = -\frac{1}{(x + y)^{2}} \lt 0$ everywhere on $(0, \infty)^{2}$, whereas any positive factored density $a(x)b(y)$ has zero mixed log-derivative.

**Note.** Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 622-622; manuscript p. 91.

---

### Example (4.11 Example 3 continued)

**Depends on:** Example (4.10 Example 3 continued), Theorem 4.3

**Statement.**
**Example 3**: (continued). Figure 4.10 displayed the conditional density of wages given experience. Since the conditional density changes with experience, wages and experience are not independent.

**Note.** Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 624-624; manuscript p. 91.

---

### Example (4.12 uncorrelated dependent pair)

**Depends on:** Definition 4.12, Definition (4.12 uncorrelated random variables)

**Statement.**
For example, suppose that $X \sim U[-1,1]$. Since it is symmetrically distributed about 0 we see that $𝔼[X]=0$ and $𝔼\left[X^{3}\right]=0$. Set $Y=X^{2}$. Then

$$
    \mathop{\mathrm{cov}}\nolimits(X, Y)=𝔼\left[X^{3}\right]-𝔼[X] 𝔼\left[X^{2}\right]=0 .
$$

Thus $X$ and $Y$ are uncorrelated yet are fully dependent! This shows that uncorrelated random variables may be dependent.

**Note (addendum).** Mathematical completion: Because $X \sim U[-1, 1]$ has bounded symmetric density $f _ {X}(x) = \frac{1}{2}\mathbb{1} _ {[-1, 1]}(x)$, all moments of $X$ and $Y = X^{2}$ are finite with $𝔼[X^{2k-1}] = \frac{1}{2}\int _ {-1}^{1} x^{2k-1}\thinspace dx = 0$ (`Theorem 2.16`, $k = 1, 2$), giving $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ (and $\mathop{\mathrm{var}}\nolimits[X] = 1/3 \gt 0$, $\mathop{\mathrm{var}}\nolimits[Y] = 4/45 \gt 0$, so $\mathop{\mathrm{corr}}\nolimits(X, Y) = 0$). Dependence follows directly from `Definition 4.11` at $(x, y) = (-1/2, 1/4)$: $F(-1/2, 1/4) = ℙ[X \le -1/2, X^{2} \le 1/4] = ℙ[X = -1/2] = 0$, whereas $F _ {X}(-1/2)F _ {Y}(1/4) = ℙ[X \le -1/2]ℙ[\vert X\vert \le 1/2] = \frac{1}{4}\cdot\frac{1}{2} = \frac{1}{8} \ne 0$ (the same zero-covariance dependence holds for *any* non-degenerate symmetric distribution with $𝔼[X^{4}] \lt \infty$, notably $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$ in `hansen_2022_econometrics :: Result (2.18 projection error orthogonality)`).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 650-656; manuscript p. 92.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (4.12 Example 1 continued)

**Depends on:** Example (4.4 Example 1), Example (4.7 Example 1 continued), Definition 4.12, Definition 4.13

**Statement.**
**Example 1**: (continued). The cross moment is

$$
    𝔼[X Y]=1 \times 1 \times 0.4+1 \times 2 \times 0.1+2 \times 1 \times 0.2+2 \times 2 \times 0.3=2.2 .
$$

The covariance is

$$
    \mathop{\mathrm{cov}}\nolimits(X, Y)=𝔼[X Y]-𝔼[X] 𝔼[Y]=2.2-1.5 \times 1.4=0.1
$$

and correlation

$$
    \mathop{\mathrm{corr}}\nolimits(X, Y)=\frac{\mathop{\mathrm{cov}}\nolimits(X, Y)}{\sqrt{\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y]}}=\frac{0.1}{\sqrt{0.25 \times 0.24}}=0.41 .
$$

This is a high correlation. As might be expected, the number of pizza slices and drinks purchased are positively and meaningfully correlated.

**Note (addendum).** Mathematical completion: In exact form, $\mathop{\mathrm{corr}}\nolimits(X, Y) = \frac{1/10}{\sqrt{(1/4)(6/25)}} = \frac{1}{\sqrt{6}} = \frac{\sqrt{6}}{6} \approx 0.408248$, which rounds to ${0.41}$ at two decimal places.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 677-695; manuscript p. 92.

---

### Example (4.12 Example 2 continued)

**Depends on:** Example (4.5 Example 2), Example (4.7 Example 2 continued), Definition 4.12, Definition 4.13

**Statement.**
**Example 2**: (continued). The cross moment is

$$
    𝔼[X Y]=\int _ {0}^{\infty} \int _ {0}^{\infty} x y \frac{1}{4}(x+y) x y \exp (-x-y) d x d y=6.
$$

The covariance is

$$
    \mathop{\mathrm{cov}}\nolimits(X, Y)=6-\left(\frac{5}{2}\right)^{2}=-\frac{1}{4}
$$

and correlation

$$
    \mathop{\mathrm{corr}}\nolimits(X, Y)=\frac{-\left(\frac{1}{4}\right)}{\sqrt{\frac{11}{4} \times \frac{11}{4}}}=-\frac{1}{11} .
$$

This is a negative correlation, meaning that the two variables co-vary in opposite directions. The magnitude of the correlation, however, is small, indicating that the co-movement is mild.

**Note (addendum).** Mathematical completion: Expanding the integrand on $[0, \infty)^{2}$ and applying Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) with $\int _ {0}^{\infty} u^{k} e^{-u}\thinspace du = k!$ (`Theorem A.28`) gives $𝔼[XY] = \frac{1}{4}\left(\int _ {0}^{\infty} x^{3} e^{-x}\thinspace dx \int _ {0}^{\infty} y^{2} e^{-y}\thinspace dy + \int _ {0}^{\infty} x^{2} e^{-x}\thinspace dx \int _ {0}^{\infty} y^{3} e^{-y}\thinspace dy\right) = \frac{1}{4}(6 \cdot 2 + 2 \cdot 6) = 6$, and exchangeability $f(x, y) = f(y, x)$ supplies $𝔼[Y] = 𝔼[X] = \frac{5}{2}$ and $\mathop{\mathrm{var}}\nolimits[Y] = \mathop{\mathrm{var}}\nolimits[X] = \frac{11}{4}$.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 697-715; manuscript p. 92-93.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Example (4.12 Example 3 & 4 continued)

**Depends on:** Example (4.7 Examples 3 and 4 continued), Definition 4.13

**Statement.**
**Example 3 \& 4**: (continued). Correlations of wages, experience, and experience are presented in the following chart known as a correlation matrix.

Correlation Matrix

| &nbsp; | Wage | Experience | Education |
| :--- | :--- | :--- | :--- |
| Wage | 1 | 0.06 | 0.40 |
| Experience | 0.06 | 1 | -0.17 |
| Education | 0.40 | -0.17 | 1 |


This shows that education and wages are highly correlated, wages and experiences mildly correlated, and education and experience negatively correlated. The last feature is likely due to the fact that the variation in experience at a point in time is mostly due to differences across cohorts (people of different ages). This negative correlation is because education levels are different across cohorts – later generations have higher average education levels.

**Note (printed slip).** The opening sentence lists experience twice. The correlation matrix labels the third variable Education.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note, any valid ${3 \times 3}$ correlation matrix $𝑹$ of non-degenerate random variables must be symmetric positive semidefinite with unit diagonal (`Theorem 4.21`; Horn and Johnson (2012, Theorem 7.2.5) Sylvester's criterion): here the leading principal minors of $𝑹$ are ${1 \gt 0}$, $1 - 0.06^{2} = 0.9964 \gt 0$, and $\det 𝑹 = 1 - (0.06^{2} + 0.40^{2} + (-0.17)^{2}) + 2(0.06)(0.40)(-0.17) = 0.79934 \gt 0$, confirming $𝑹$ is strictly positive definite.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 717-728; manuscript p. 93.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (4.14 Example 1 continued)

**Depends on:** Example (4.4 Example 1), Example (4.6 Example 1 continued), Definition 4.14

**Statement.**
**Example 1**: (continued): The conditional expectation for the number of drinks per customer is

$$
    \begin{aligned}
    & 𝔼[Y \mid X=1]=\frac{1 \times 0.4+2 \times 0.1}{0.5}=1.2 \cr
    & 𝔼[Y \mid X=2]=\frac{1 \times 0.2+2 \times 0.3}{0.5}=1.6 .
    \end{aligned}
$$

Thus the restaurant can expect to serve (on average) more drinks to customers who purchase two slices of pizza.

**Note.** Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 807-816; manuscript p. 94-95.

---

### Example (4.14 Example 2 continued)

**Depends on:** Example (4.10 Example 2 continued), Definition 4.14

**Statement.**
**Example 2**: (continued): The conditional expectation of $Y$ given $X=x$ is

$$
    \begin{aligned}
    𝔼[Y \mid X=x] & =\int _ {0}^{\infty} y f _ {Y \mid X}(y \mid x) d y \cr
    & =\int _ {0}^{\infty} y \frac{\left(x y+y^{2}\right) \exp (-y)}{x+2} d y \cr
    & =\frac{2 x+6}{x+2}.
    \end{aligned}
$$

This conditional expectation function is downward sloping for $x \geq 0$. Thus as $x$ increases the expected value of $Y$ declines.

**Note (addendum).** Mathematical completion: For $x \gt 0$ (where $f _ {X}(x) \gt 0$), substituting $\int _ {0}^{\infty} y^{2} e^{-y}\thinspace dy = 2$ and $\int _ {0}^{\infty} y^{3} e^{-y}\thinspace dy = 6$ (`Theorem A.28`) gives $m(x) = \frac{2x + 6}{x + 2} = 2 + \frac{2}{x + 2}$ (extending continuously to $m(0) = 3$ as $x \downarrow 0$). Differentiating yields $m^{\prime}(x) = -\frac{2}{(x + 2)^{2}} \lt 0$ for all $x \ge 0$, confirming that $m(x)$ is strictly decreasing from ${3}$ toward $\lim _ {x \to \infty} m(x) = 2$.

**Note.** Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 822-832; manuscript p. 95.

---

### Example (4.14 Example 3 continued)

**Depends on:** Example (4.10 Example 3 continued), Definition 4.14

**Statement.**
**Example 3**: (continued). The conditional expectation of wages given experience is displayed in Figure 4.11(a). The x-axis is years of experience. The y-axis is wages. You can see that the expected wage is about &#8203;\$16.50 for 0 years of experience, and increases near linearily to about &#8203;\$26 by 20 years of experience. Above 20 years of experience the expected wage falls, reaching about &#8203;\$21 by 50 years of experience. Overall the shape of the wage-experience profile is an inverted U-shape, increasing for the early years of experience, and decreasing in the more advanced years.

*[Figure 4.11: image not reproduced; see manuscript p. 95.]*
(a) Wages Given Experience    (b) Wages Given Education
Figure 4.11: Conditional Expectation Functions

**Note.** Figure 4.11(a), “Wages Given Experience”, gives the curve. Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 834-834, 818-820; manuscript p. 95.

---

### Example (4.14 Example 4 continued)

**Depends on:** Example (4.8 Example 4 continued), Definition 4.14

**Statement.**
**Example 4**: (continued). The conditional expectation of wages given education is displayed in Figure 4.11(b). The x-axis is years of education. Since education is discrete the conditional mean is a discrete function as well. Examining Figure 4.11(b) we see that the conditional expectation is monotonically increasing in years of education. The mean is &#8203;\$11.75 for an individual with 8 years of education, &#8203;\$17.61 for an individual with 12 years of education, &#8203;\$21.49 for an individual with 14 years, &#8203;\$30.12 for 16 years, &#8203;\$35.16 for 18 years, and &#8203;\$51.76 for 20 years.

**Note.** Panel (b) of Figure 4.11 gives the education comparison. The shared figure caption accompanies Example 3 in this section. Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 836-836; manuscript p. 95.

---

### Example (4.15 two-point conditional mean)

**Depends on:** Definition (4.15 conditional expectation as a random variable), Example (4.14 Example 1 continued)

**Statement.**
What does this mean? Take our example 1. We found that $𝔼[Y \mid X=1]=1.2$ and $𝔼[Y \mid X=2]=1.6$. We also know that $ℙ[X=1]=ℙ[X=2]=0.5$. Thus $m(X)$ is a random variable with a two-point distribution, equalling 1.2 and 1.6 each with probability one-half.

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 842-842; manuscript p. 96.

---

### Example (4.15 Example 1 continued)

**Depends on:** Example (4.14 Example 1 continued), Theorem 4.13

**Statement.**
**Example 1**: (continued): We calculated earlier that $𝔼[Y]=1.4$. Using the law of iterated expectations

$$
    \begin{aligned}
    𝔼[Y] & =𝔼[Y \mid X=1] ℙ[X=1]+𝔼[Y \mid X=2] ℙ[X=2] \cr
    & =1.2 \times 0.5+1.6 \times 0.5 \cr
    & =1.4
    \end{aligned}
$$

which is the same.

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 874-884; manuscript p. 96.

---

### Example (4.15 Example 2 continued)

**Depends on:** Example (4.14 Example 2 continued), Theorem 4.13

**Statement.**
**Example 2**: (continued): We calculated that $𝔼[Y]=5 / 2$. Using the law of iterated expectations

$$
    \begin{aligned}
    𝔼[Y] & =\int _ {0}^{\infty} 𝔼[Y \mid X=x] f _ {X}(x) d x \cr
    & =\int _ {0}^{\infty}\left(\frac{2 x+6}{x+2}\right)\left(\frac{x^{2}+2 x}{4} \exp (-x)\right) d x \cr
    & =\int _ {0}^{\infty}\left(\frac{x^{2}+3 x}{2}\right) \exp (-x) d x \cr
    & =\frac{5}{2}
    \end{aligned}
$$

which is the same.

**Note (addendum).** Mathematical completion: The benchmark $𝔼[Y] = \frac{5}{2}$ follows from $𝔼[X] = \frac{5}{2}$ (`Example (4.7 Example 2 continued)`) by symmetry $f(x, y) = f(y, x)$; on $(0, \infty)$, factoring $x^{2} + 2x = x(x + 2)$ cancels $x + 2 \gt 0$, leaving $\frac{1}{4}\int _ {0}^{\infty} (2x^{2} + 6x)e^{-x}\thinspace dx = \frac{1}{2}(2! + 3 \cdot 1!) = \frac{5}{2}$ (`Theorem A.28`).

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 886-897; manuscript p. 97.

---

### Example (4.15 Example 4 continued)

**Depends on:** Example (4.14 Example 4 continued), Theorem 4.13

**Statement.**
**Example 4**: (continued). The conditional expectation of wages given education is displayed in Figure 4.11(b). The marginal probabilities of education were displayed in Figure 2.2(b). By the law of iterated expectations the unconditional expectation of wages is the sum of the products of these two displays. This is

$$
    \begin{aligned}
    𝔼[\text { wage }] & =11.75 \times 0.027+12.20 \times 0.011+13.78 \times 0.011+13.78 \times 0.011+14.04 \times 0.026+17.61 \times 0.274 \cr
    & +20.17 \times 0.182+21.49 \times 0.111+30.12 \times 0.229+35.16 \times 0.092+51.76 \times 0.037 \cr
    & ={\char"24} 23.90 .
    \end{aligned}
$$

This equals the average wage.

**Note (printed slip).** The wage calculation prints the product 13.78 × 0.011 twice. Counting it once gives 23.89686, which rounds to the stated &#8203;\$23.90.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note on the duplicated ${13.78 \times 0.011}$ product, verify that the ten distinct education-category shares sum to ${0.027} + 0.011 + 0.011 + 0.026 + 0.274 + 0.182 + 0.111 + 0.229 + 0.092 + 0.037 = 1.000$ (whereas including the duplicated fourth term gives weight sum ${1.011}$ and ${24.04844}$), so the exact ten-category weighted average under `Theorem 4.13` (`hansen_2022_econometrics :: Theorem 2.1`) is ${23.89686}$, rounding to ${23.90}$ dollars.

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 899-909; manuscript p. 97.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (4.16 Example 1 continued)

**Depends on:** Example (4.14 Example 1 continued), Definition 4.15, Result (4.16 conditional variance in terms of conditional moments)

**Statement.**
**Example 1**: (continued): The conditional variance for the number of drinks per customer is

$$
    \begin{aligned}
    & 𝔼\left[Y^{2} \mid X=1\right]-(𝔼[Y \mid X=1])^{2}=\frac{1^{2} \times 0.4+2^{2} \times 0.1}{0.5}-1.2^{2}=0.16 \cr
    & 𝔼\left[Y^{2} \mid X=2\right]-(𝔼[Y \mid X=2])^{2}=\frac{1^{2} \times 0.2+2^{2} \times 0.3}{0.5}-1.6^{2}=0.24 .
    \end{aligned}
$$

The variability of the number of drinks purchased is greater for customers who purchase two slices of pizza.

**Note (addendum).** Mathematical completion: Checking `Theorem 4.14` (`hansen_2022_econometrics :: Theorem 2.8`), within-group variance is $𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] = 0.16 \times 0.5 + 0.24 \times 0.5 = 0.20$ and across-group variance is $\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] = (1.2 - 1.4)^{2} \times 0.5 + (1.6 - 1.4)^{2} \times 0.5 = 0.04$, summing to $0.20 + 0.04 = 0.24 = \mathop{\mathrm{var}}\nolimits[Y]$ (`Example (4.7 Example 1 continued)`), while $\sigma^{2}(1) = 0.16 \ne 0.24 = \sigma^{2}(2)$ exhibits conditional heteroskedasticity (`hansen_2022_econometrics :: Definition 2.4`).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 949-958; manuscript p. 98.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (4.16 Example 2 continued)

**Depends on:** Example (4.14 Example 2 continued), Definition 4.15, Result (4.16 conditional variance in terms of conditional moments)

**Statement.**
**Example 2**: (continued): The conditional second moment is

$$
    \begin{aligned}
    𝔼\left[Y^{2} \mid X=x\right] & =\int _ {0}^{\infty} y^{2} f _ {Y \mid X}(y \mid x) d y \cr
    & =\int _ {0}^{\infty} y^{2} \frac{\left(x y+y^{2}\right) \exp (-y)}{x+2} d y \cr
    & =\frac{6 x+24}{x+2} .
    \end{aligned}
$$

The conditional variance is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x] & =𝔼\left[Y^{2} \mid X=x\right]-(𝔼[Y \mid X=x])^{2} \cr
    & =\frac{6 x+24}{x+2}-\left(\frac{2 x+6}{x+2}\right)^{2} \cr
    & =\frac{2 x^{2}+12 x+12}{(x+2)^{2}} .
    \end{aligned}
$$

This varies with $x$.

**Note (addendum).** Mathematical completion: For $x \gt 0$, evaluating $\int _ {0}^{\infty} y^{3} e^{-y}\thinspace dy = 3! = 6$ and $\int _ {0}^{\infty} y^{4} e^{-y}\thinspace dy = 4! = 24$ (`Theorem A.28`) yields $𝔼[Y^{2} \mid X = x] = \frac{6x + 24}{x + 2}$, and $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] = \frac{2x^{2} + 12x + 12}{(x + 2)^{2}} = 2 + \frac{4(x + 1)}{(x + 2)^{2}}$ has derivative $-\frac{4x}{(x + 2)^{3}} \lt 0$ for all $x \gt 0$ (strictly decreasing from ${3}$ as $x \downarrow 0$ toward ${2}$ as $x \to \infty$, hence conditionally heteroskedastic under `hansen_2022_econometrics :: Definition 2.4`).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 960-980; manuscript p. 98.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (4.16 Example 3 continued)

**Depends on:** Example (4.14 Example 3 continued), Definition 4.15

**Statement.**
**Example 3**: (continued). The conditional variance of wages given experience is displayed in Figure 4.12(a). We see that the variance is a hump-shaped function of experience. The variance substantially increases between 0 and 25 years of experience, and then falls somewhat between 25 and 50 years of experience.

*[Figure 4.12: image not reproduced; see manuscript p. 99.]*

(a) Wages Given Experience

(b) Wages Given Education

Figure 4.12: Conditional Variance Functions

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 982-982, 986-992; manuscript p. 98-99.

---

### Example (4.16 Example 4 continued)

**Depends on:** Example (4.14 Example 4 continued), Definition 4.15

**Statement.**
**Example 4**: (continued). The conditional variance of wages given education is displayed in Figure 4.12(b). The conditional variance is strongly varying as a function of education. The variance for high school graduates is 150, that for college graduates 573, and those with professional degrees 1646. These are large and meaningful changes. It means that while the average level of wages increases significantly with education level, so does the spread of the wage distribution. The effect of education on the conditional variance is much stronger than the effect of experience.

**Note.** Panel (b) of Figure 4.12 gives the education comparison. The shared figure caption accompanies Example 3 in this section. Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 984-984; manuscript p. 98.

---

### Example (4.22 transformed exponential pair)

**Depends on:** Theorem 4.24, Definition 4.22

**Statement.**
**Example**: Let $X _ {1}$ and $X _ {2}$ be independent with densities $e^{-x _ {1}}$ and $e^{-x _ {2}}$. Take the transformation $Y _ {1}=X _ {1}$ and $Y _ {2}=X _ {1}+X _ {2}$. The inverse transformation is $X _ {1}=Y _ {1}$ and $X _ {2}=Y _ {2}-Y _ {1}$ with derivative matrix

$$
    \frac{\partial}{\partial y^{\prime}} h(y)=\left(\begin{array}{cc}
    1 & 0 \cr
    -1 & 1
    \end{array}\right) .
$$

Thus $J=1$. The support for $Y$ is $\left\lbrace0 \leq Y _ {1} \leq Y _ {2}\lt\infty\right\rbrace$. The joint density is therefore

$$
    f _ {Y}(y)=e^{-y _ {2}} \mathbb{1}\left\lbrace y _ {1} \leq y _ {2}\right\rbrace .
$$

We can calculate the marginal density of $Y _ {2}$ by integrating over $Y _ {1}$. This is

$$
    f _ {2}\left(y _ {2}\right)=\int _ {0}^{\infty} e^{-y _ {2}} \mathbb{1}\left\lbrace y _ {1} \leq y _ {2}\right\rbrace d y _ {1}=\int _ {0}^{y _ {2}} e^{-y _ {2}} d y _ {1}=y _ {2} e^{-y _ {2}}
$$

on $y _ {2} \in ℝ$. This is a gamma density with parameters $\alpha=2, \beta=1$.

**Note (printed slip).** The conclusion writes f₂(y₂) = y₂ e^{−y₂} “on y₂ ∈ ℝ,” whereas the support 0 ≤ Y₁ ≤ Y₂ < ∞ gives f₂(y₂) = y₂ e^{−y₂} for y₂ ≥ 0 and 0 for y₂ < 0.

**Note (addendum).** Mathematical completion: Because $X _ {1}, X _ {2}$ have joint density $f _ {X}(x _ {1}, x _ {2}) = e^{-x _ {1} - x _ {2}}\mathbb{1}\lbrace x _ {1} \gt 0, x _ {2} \gt 0\rbrace$ on $U = (0, \infty)^{2}$ (`Definition (3.9 exponential distribution)` and `Theorem 4.2`), the linear diffeomorphism $(y _ {1}, y _ {2}) = (x _ {1}, x _ {1} + x _ {2})$ maps $U$ onto the open wedge $V = \lbrace(y _ {1}, y _ {2}) \in ℝ^{2} : 0 \lt y _ {1} \lt y _ {2}\rbrace$; thus by `Theorem 4.24` the full joint density on $ℝ^{2}$ must retain $y _ {1} \ge 0$ (or $y _ {1} \gt 0$) as well as $y _ {1} \le y _ {2}$, namely $f _ {Y}(y _ {1}, y _ {2}) = e^{-y _ {2}}\mathbb{1}\lbrace0 \le y _ {1} \le y _ {2}\rbrace$, which explains why integrating $f _ {Y}(y _ {1}, y _ {2})$ over $y _ {1} \in (-\infty, \infty)$ truncates below at $y _ {1} = 0$ for $y _ {2} \ge 0$ and vanishes for $y _ {2} \lt 0$ (`Definition (3.17 gamma distribution)`).

**Note.** Sections 3.9 and 3.17 give the exponential and gamma parameterizations. Section 4.22 Multivariate Transformations. Source passage: Ch_04/Ch_04.md, lines 1324-1345; manuscript p. 104.

---

### Example (4.23 sum of uniforms)

**Depends on:** Theorem 4.25

**Statement.**
**Example**: Suppose $X \sim U[0,1]$ and $Y \sim U[0,1]$ are independent and $Z=X+Y$. $Z$ has support [0,2]. By the convolution theorem $Z$ has density

$$
    \begin{aligned}
    \int _ {-\infty}^{\infty} f _ {X}(s) f _ {Y}(z-s) d s & =\int _ {-\infty}^{\infty} \mathbb{1}\lbrace0 \leq s \leq 1\rbrace \mathbb{1}\lbrace0 \leq z-s \leq 1\rbrace d s \cr
    & =\int _ {0}^{1} \mathbb{1}\lbrace0 \leq z-s \leq 1\rbrace d s \cr
    & =\left\lbrace\begin{array}{cc}
    \int _ {0}^{z} d s & z \leq 1 \cr
    \int _ {z-1}^{1} d s & 1 \leq z \leq 2
    \end{array}\right. \cr
    & =\left\lbrace\begin{array}{cc}
    z & z \leq 1 \cr
    2-z & 1 \leq z \leq 2 .
    \end{array}\right.
    \end{aligned}
$$

Thus the density of $Z$ has a triangle or "tent" shape on [0,1].

**Note (printed slip).** The closing sentence states that the density of Z has a triangle (“tent”) shape on [0, 1]; read [0, 2], matching the stated support and two-branch formula above.

**Note (addendum).** Mathematical completion: Complementing the $[0, 2]$ support slip (cf. Davidson (1994, Example 11.2)), the intersection $\lbrace0 \le s \le 1\rbrace \cap \lbrace0 \le z - s \le 1\rbrace = \lbrace\max(0, z - 1) \le s \le \min(1, z)\rbrace$ is nonempty if and only if $0 \le z \le 2$; thus the first branch $f _ {Z}(z) = z$ holds for $0 \le z \le 1$ (not for all $z \le 1$, where $z \lt 0$ would yield negative values), $f _ {Z}(z) = 2 - z$ holds for $1 \le z \le 2$, and $f _ {Z}(z) = 0$ for $z \lt 0$ or $z \gt 2$.

**Note.** Section 3.8 gives the uniform law. Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1361-1378; manuscript p. 105.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (4.23 sum of exponentials)

**Depends on:** Theorem 4.25

**Statement.**
**Example**: Suppose $X$ and $Y$ are independent each with density $\lambda^{-1} \exp (-x / \lambda)$ on $x \geq 0$, and $Z=X+Y$. $Z$ has support $[0, \infty)$. By the convolution theorem

$$
    \begin{aligned}
    f _ {Z}(z) & =\int _ {-\infty}^{\infty} f _ {X}(t) f _ {Y}(z-t) d t \cr
    & =\int _ {-\infty}^{\infty} \mathbb{1}\lbrace t \geq 0\rbrace \mathbb{1}\lbrace z-t \geq 0\rbrace \frac{1}{\lambda} e^{-t / \lambda} \frac{1}{\lambda} e^{-(z-t) / \lambda} d t \cr
    & =\int _ {0}^{z} \frac{1}{\lambda^{2}} e^{-z / \lambda} d t \cr
    & =\frac{z}{\lambda^{2}} e^{-z / \lambda} .
    \end{aligned}
$$

This is a gamma density with parameters $\alpha=2$ and $\beta=1 / \lambda$.

**Note (addendum).** Mathematical completion: Requires scale parameter ${\lambda \gt 0}$ (`Definition (3.9 exponential distribution)`), and because $\lbrace t \ge 0\rbrace \cap \lbrace z - t \ge 0\rbrace = \lbrace0 \le t \le z\rbrace$ is empty when $z \lt 0$, the full density on $ℝ$ is $f _ {Z}(z) = \frac{z}{\lambda^{2}}e^{-z/\lambda}\mathbb{1}\lbrace z \ge 0\rbrace$ ($\mathop{\mathrm{gamma}}\nolimits(2, 1/\lambda)$ in `Definition (3.17 gamma distribution)`).

**Note.** Sections 3.9 and 3.17 give the exponential scale and gamma rate conventions. Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1380-1391; manuscript p. 105.

---

### Example (4.24 binomial-Poisson sales)

**Depends on:** Definition (4.24 hierarchical distribution)

**Statement.**
For example suppose we want a model for the number of sales at a retail store. A baseline model is that the store has $N$ customers who each make a binary decision to buy or not with some probability $p$. This is a binomial model for sales, $X \sim \mathop{\mathrm{binomial}}\nolimits(N, p)$. If the number of customers $N$ is unobserved we can also model it as a random variable. A simple model is $N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda)$. We examine this model below.

**Binomial-Poisson**. This is the retail sales model described above. The distribution of sales $X$ given $N$ customers is binomial and the distribution of the number of customers is Poisson.

$$
    \begin{aligned}
    & X \mid N \sim \mathop{\mathrm{binomial}}\nolimits(N, p) \cr
    & N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda) .
    \end{aligned}
$$

The marginal distribution of $X$ equals

$$
    \begin{aligned}
    ℙ[X=x] & =\sum _ {n=x}^{\infty}\binom{n}{x} p^{x}(1-p)^{n-x} \frac{e^{-\lambda} \lambda^{n}}{n!} \cr
    & =\frac{(\lambda p)^{x} e^{-\lambda}}{x!} \sum _ {n=x}^{\infty} \frac{((1-p) \lambda)^{n-x}}{(n-x)!} \cr
    & =\frac{(\lambda p)^{x} e^{-\lambda}}{x!} \sum _ {t=0}^{\infty} \frac{((1-p) \lambda)^{t}}{t!} \cr
    & =\frac{(\lambda p)^{x} e^{-\lambda p}}{x!} .
    \end{aligned}
$$

The first equality is the sum of the binomial multiplied by the Poisson. The second line writes out the factorials and combines terms. The third line makes the change-of-variables $t=n-x$. The last line recognizes that the sum is over a Poisson density with parameter $(1-p) \lambda$. The result in the final line is the probability mass function for the Poisson $(\lambda p)$ distribution. Thus

$$
    X \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda p) .
$$

Hence the Binomial-Poisson model implies a Poisson distribution for sales!

This shows the (perhaps surprising) result that if customers arrive with a Poisson distribution and each makes a Bernoulli decision then total sales are distributed as Poisson.

**Note (addendum).** Mathematical completion: Assumes ${\lambda \gt 0}$ and $p \in [0, 1]$ (using $0^{0} := 1$ at $p \in \lbrace0, 1\rbrace$, with $\mathop{\mathrm{Poisson}}\nolimits(0) := \delta _ {0}$ at $p = 0$), and evaluates $ℙ[X = x]$ for integers $x \in \lbrace0, 1, 2, \ldots\rbrace$. Because $ℙ[X = x \mid N = n] = 0$ whenever $0 \le n \lt x$ (with $\mathop{\mathrm{binomial}}\nolimits(0, p)$ the point mass $\delta _ {0}$), the law of total probability (`Theorem 1.6`) $\sum _ {n=0}^{\infty} ℙ[X = x \mid N = n]ℙ[N = n]$ starts at $n = x$; in the final step, $\sum _ {t=0}^{\infty} \frac{((1 - p)\lambda)^{t}}{t!} = e^{(1 - p)\lambda}$ is the exponential Maclaurin series (`Definition A.16`), giving $e^{-\lambda}e^{(1 - p)\lambda} = e^{-\lambda p}$.

**Note.** Sections 3.4 and 3.6 define the component laws. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1397-1397, 1430-1458; manuscript p. 105-106.

---

### Example (4.24 beta-binomial sales)

**Depends on:** Definition (4.24 hierarchical distribution)

**Statement.**
**Beta-Binomial**. Returning to the retail sales model, again assume that sales given customers is binomial, but now consider the case that the probability $p$ of a sale is heterogeneous. This can be modeled by treating $p$ as random. A simple model appropriate for a probability is $p \sim \mathop{\mathrm{beta}}\nolimits(\alpha, \beta)$. The hierarchical model is

$$
    \begin{aligned}
    & X \mid N \sim \mathop{\mathrm{binomial}}\nolimits(N, p) \cr
    & p \sim \mathop{\mathrm{beta}}\nolimits(\alpha, \beta) .
    \end{aligned}
$$

The marginal distribution of $X$ is

$$
    \begin{aligned}
    ℙ[X=x] & =\int _ {0}^{1}\binom{N}{x} p^{x}(1-p)^{N-x} \frac{p^{\alpha-1}(1-p)^{\beta-1}}{B(\alpha, \beta)} d p \cr
    & =\frac{B(x+\alpha, N-x+\beta)}{B(\alpha, \beta)}\binom{N}{x}
    \end{aligned}
$$

for $x=0, \ldots, N$. This is different from the binomial, and is known as the **beta-binomial** distribution. It is more dispersed than the binomial distribution. The beta-binomial is used occassionally in economics.

**Note (printed slip).** The displayed hierarchy prints X &#124; N ~ binomial(N, p) with p ~ beta(α, β); since p is the random parameter (with N fixed), read X &#124; p ~ binomial(N, p) (or X &#124; N, p ~ binomial(N, p)), as used in the marginal integral.

**Note (addendum).** Mathematical completion: Complementing the printed conditioning slip, assume $N \in \lbrace1, 2, \ldots\rbrace$ and ${\alpha \gt 0, \beta \gt 0}$ (`Definition (3.20 beta distribution and beta function)`, so $x + \alpha \gt 0$ and $N - x + \beta \gt 0$ for all $x \in \lbrace0, \ldots, N\rbrace$). To prove the asserted overdispersion relative to $\mathop{\mathrm{binomial}}\nolimits(N, \bar{p})$ at the matched mean $\bar{p} := 𝔼[p] = \frac{\alpha}{\alpha + \beta}$ (where $\mathop{\mathrm{var}}\nolimits[p] = \frac{\alpha\beta}{(\alpha + \beta)^{2}(\alpha + \beta + 1)} \gt 0$ by `Result (3.20 beta moments)`), `Theorem 4.13` gives $𝔼[X] = 𝔼[𝔼[X \mid p]] = 𝔼[Np] = N\bar{p}$ (`Result (3.4 binomial moments)`), and `Theorem 4.14` gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[Np(1 - p)] + \mathop{\mathrm{var}}\nolimits[Np] = N(\bar{p}(1 - \bar{p}) - \mathop{\mathrm{var}}\nolimits[p]) + N^{2}\mathop{\mathrm{var}}\nolimits[p] = N\bar{p}(1 - \bar{p}) + N(N - 1)\mathop{\mathrm{var}}\nolimits[p] = N\bar{p}(1 - \bar{p})\frac{\alpha + \beta + N}{\alpha + \beta + 1}$; thus $X$ is strictly more dispersed than $\mathop{\mathrm{binomial}}\nolimits(N, \bar{p})$ for every $N \ge 2$ (whereas for $N = 1$, $X \sim \mathop{\mathrm{Bernoulli}}\nolimits(\bar{p})$ has identical variance $\bar{p}(1 - \bar{p}){}$).

**Note.** Sections 3.4 and 3.20 define the binomial and beta laws and the beta normalizing constant. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1460-1478; manuscript p. 106-107.

---

### Example (4.24 normal variance mixture)

**Depends on:** Definition (4.24 hierarchical distribution), Theorem 4.13, Exercise 2.16

**Statement.**
**Variance Mixtures**. The normal distributions has "thin tails" , meaning that the density decays rapidly to zero. We can create a random variable with thicker tails by a normal variance mixture. Consider the hierarchical model

$$
    \begin{aligned}
    & X \mid Q \sim \mathrm{\nobreakspace N}(0, Q) \cr
    & Q \sim F
    \end{aligned}
$$

for some distribution $F$ such that $𝔼[Q]=1$ and $𝔼\left[Q^{2}\right]=\kappa$. The first four moments of $X$ are

$$
    \begin{aligned}
    𝔼[X] & =𝔼[𝔼[X \mid Q]]=0 \cr
    𝔼\left[X^{2}\right] & =𝔼\left[𝔼\left[X^{2} \mid Q\right]\right]=𝔼[Q]=1 \cr
    𝔼\left[X^{3}\right] & =𝔼\left[𝔼\left[X^{3} \mid Q\right]\right]=0 \cr
    𝔼\left[X^{4}\right] & =𝔼\left[𝔼\left[X^{4} \mid Q\right]\right]=𝔼\left[3 Q^{2}\right]=3 \kappa .
    \end{aligned}
$$

These calculations use the moment properties of the normal which will be introduced in the next chapter. The first three moments of $X$ match those of the standard normal. The fourth moment is ${3 \kappa}$ (see Exercise 2.16) while that of the standard normal is 3. Since ${\kappa \geq 1}$ this means that $X$ can have thicker tails than the standard normal.

**Note (addendum).** Mathematical completion: Because $Q$ serves as a conditional variance, $F$ must be supported on $[0, \infty)$ ($ℙ[Q \ge 0] = 1$, interpreting $\mathrm{N}(0, 0)$ as the point mass $\delta _ {0}$ at ${0}$ when $Q = 0$). Representing $X = \sqrt{Q}\thinspace Z$ with $Z \sim \mathrm{N}(0, 1)$ independent of $Q$ and assuming $𝔼[Q^{2}] = \kappa \lt \infty$, `Theorem 4.5` and `Theorem 5.4` give $𝔼[X^{4}] = 𝔼[Q^{2}]𝔼[Z^{4}] = 3\kappa \lt \infty$, which implies $𝔼\vert X\vert^{k} \lt \infty$ for $k = 1, 2, 3, 4$ (`Theorem 2.11` / `Result (2.26 finiteness of lower moments)`) so `Theorem 4.13` applies legitimately to all four moments. Moreover, $\kappa - 1 = 𝔼[Q^{2}] - (𝔼[Q])^{2} = \mathop{\mathrm{var}}\nolimits[Q] \ge 0$ (`Theorem 2.6`) proves ${\kappa \ge 1}$ directly, with strictly leptokurtic fourth moment ${3\kappa \gt 3}$ if and only if $\mathop{\mathrm{var}}\nolimits[Q] \gt 0$ (`Result (2.16 variance and degeneracy)`).

**Note.** The calculation uses the normal moments from the next chapter. The source also points to Exercise 2.16 after giving the fourth moment. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1480-1500; manuscript p. 107.

---

### Example (4.24 two normal types)

**Depends on:** Definition (4.24 hierarchical distribution)

**Statement.**
**Normal Mixtures**. The model is

$$
    \begin{aligned}
    & \quad X \mid T \sim\left\lbrace\begin{array}{l}
    \mathrm{N}\left(\mu _ {1}, \sigma _ {1}^{2}\right) \quad \text { if } \quad T=1 \cr
    \mathrm{\nobreakspace N}\left(\mu _ {2}, \sigma _ {2}^{2}\right) \quad \text { if } \quad T=2
    \end{array}\right. \cr
    & ℙ[T=1]=p \cr
    & ℙ[T=2]=1-p .
    \end{aligned}
$$

Normal mixtures are commonly used in economics to model contexts with multiple "latent types". The random variable $T$ determines the "type" from which the random variable $X$ is drawn. The marginal density of $X$ equals the mixture of normals density

$$
    f\left(x \mid p _ {1}, \mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2}\right)=p \phi _ {\sigma _ {1}}\left(x-\mu _ {1}\right)+(1-p) \phi _ {\sigma _ {2}}\left(x-\mu _ {2}\right) .
$$

**Note (printed slip).** The density arguments include p₁, while the model and both mixture weights use p.

**Note (addendum).** Mathematical completion: Complementing the $p _ {1}$ subscript slip, require $p \in [0, 1]$ and $\sigma _ {1} \gt 0, \sigma _ {2} \gt 0$ (`Definition (3.25 mixture of normals)`, where $\phi _ {\sigma}(u) = \frac{1}{\sigma\sqrt{2\pi}}\exp(-u^{2}/(2\sigma^{2})){}$). Because the latent type $T \in \lbrace1, 2\rbrace$ is discrete rather than continuous, the marginal density follows from the law of total probability (`Theorem 1.6`) applied to the CDF, $F _ {X}(x) = p\thinspace ℙ[X \le x \mid T = 1] + (1 - p)\thinspace ℙ[X \le x \mid T = 2] = p\int _ {-\infty}^{x}\phi _ {\sigma _ {1}}(u - \mu _ {1})\thinspace du + (1 - p)\int _ {-\infty}^{x}\phi _ {\sigma _ {2}}(u - \mu _ {2})\thinspace du$, differentiated with respect to $x$ via `Theorem A.20`.

**Note.** The subscripted phi denotes the normal density at the indicated standard deviation. The normal density notation is given in Section 3.12. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1502-1519; manuscript p. 107.

---

### Example (4.26 identification of the mean)

**Depends on:** Definition 4.23

**Statement.**
Take, for example, the mean $\mu=𝔼[Y]$. It is uniquely determined if $𝔼\vert Y\vert\lt\infty$, so it is clear that $\mu$ is identified for the set $ℱ=\left\lbrace F: \int _ {-\infty}^{\infty}\vert y\vert d F(y)\lt\infty\right\rbrace$. However, $\mu$ is also defined when it is either positive or negative infinity. Hence, defining $I _ {1}$ and $I _ {2}$ as in (2.8) and (2.9), we can deduce that $\mu$ is identified on the set $ℱ=\left\lbrace F:\left\lbrace I _ {1}\lt\infty\right\rbrace \cup\left\lbrace I _ {2}\gt-\infty\right\rbrace\right\rbrace$.

**Referenced equations:**

$$
    \begin{aligned}
    & I _ {1}=\int _ {0}^{\infty} x d F(x)  \qquad (2.8)
    \end{aligned}
$$

$$
    \begin{aligned}
    & I _ {2}=\int _ {-\infty}^{0} x d F(x). \qquad (2.9)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Here $Y$ is fully observed ($M(F) = F$) and the parameter space is extended from $ℝ$ (`Definition 4.23`) to $\overline{ℝ} = [-\infty, +\infty]$ (`Definition 2.23`; cf. `hansen_2022_econometrics :: Definition 2.10`): since $I _ {1} = \int _ {0}^{\infty} y\thinspace dF(y) \in [0, +\infty]$ and $I _ {2} = \int _ {-\infty}^{0} y\thinspace dF(y) \in [-\infty, 0]$ (uniquely determined by $F$ via Dynkin's $\pi\text{-}\lambda$ theorem), $\lbrace I _ {1} \lt \infty\rbrace \cup \lbrace I _ {2} \gt -\infty\rbrace$ is the exact domain on which $\mu = I _ {1} + I _ {2} \in [-\infty, +\infty]$ avoids the indeterminate form $+\infty - \infty$, whereas finite real-valued identification ($\mu \in ℝ$) holds on $\lbrace F : I _ {1} \lt \infty \text{ and } I _ {2} \gt -\infty\rbrace = \lbrace F : \int _ {-\infty}^{\infty} \vert y\vert\thinspace dF(y) \lt \infty\rbrace$.

**Note.** The passage allows the mean to take extended-real values as well as finite values. Section 4.26 Identification. Source passage: Ch_04/Ch_04.md, lines 1549-1549; manuscript p. 108.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (4.26 identification under censoring)

**Depends on:** Definition 4.23

**Statement.**
It might seem as if identification is a general property for parameters so long as we exclude degenerate cases. This is true for moments but not necessarily for more complicated parameters. As a case in point, consider censoring. Let $Y$ be a random variable with distribution $F$. Let $Y$ be censored from above, and $Y^{\ast}$ defined by the censoring rule

$$
    Y^{\ast}= \begin{cases}Y & \text { if } Y \leq \tau \cr \tau & \text { if } Y\gt\tau .\end{cases}
$$

That is, $Y^{\ast}$ is capped at the value $\tau$. The variable $Y^{\ast}$ has distribution

$$
    F^{\ast}(u)=\left\lbrace\begin{array}{cc}
    F(u) & \text { for } u \leq \tau \cr
    1 & \text { for } u \geq \tau .
    \end{array}\right.
$$

Let $\mu=𝔼[Y]$ be the parameter of interest. The difficulty is that we cannot calculate $\mu$ from $F^{\ast}$ except in the trivial case where there is no censoring $ℙ[Y \geq \tau]=0$. Thus the mean $\mu$ is not identified from the censored distribution.

A typical solution to the identification problem is to assume a parametric distribution. For example, let $ℱ$ be the set of normal distributions $Y \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. It is possible to show that the parameters ( $\mu, \sigma^{2}$ ) are identified for all $F \in ℱ$. That is, if we know that the uncensored distribution is normal, we can uniquely determine the parameters from the censored distribution. This is called **parametric identification** as identification is restricted to a parametric class of distributions. In modern econometrics this is viewed as a second-best solution as identification has been achieved only through the use of an arbitrary and unverifiable parametric assumption.

A pessimistic conclusion might be that it is impossible to identify parameters of interest from censored data without parametric assumptions. Interestingly, this pessimism is unwarranted. It turns out that we can identify the quantiles $q(\alpha)$ of $F$ for $\alpha \leq ℙ[Y \leq \tau]$. For example, if 20\% of the distribution is censored we can identify all quantiles for $\alpha \in(0,0.8)$. This is called **nonparametric identification** as the parameters are identified without restriction to a parametric class.

What we have learned from this little exercise is that in the context of censored data moments can only be parametrically identified while non-censored quantiles are nonparametrically identified. Part of the message is that a study of identification can help focus attention on what can be learned from the data distributions available.

**Note (printed slip).** The displayed CDF F*(u) writes u ≤ τ on the first branch and u ≥ τ on the second; since Y* ≤ τ always implies F*(τ) = 1, read u < τ on the first branch.

**Note (addendum).** Mathematical completion: Complementing the branch-boundary slip in $F^{\ast}(u) = F(u)\mathbb{1}\lbrace u \lt \tau\rbrace + \mathbb{1}\lbrace u \ge \tau\rbrace$ (`Definition (2.22 censored random variable)`), all three identification claims match `hansen_2022_econometrics :: Definition (2.32 parametric identification)` and `hansen_2022_econometrics :: Definition (2.32 nonparametric identification)` with crisp proofs: (1) *Nonparametric non-identification of* $\mu = 𝔼[Y]$: Observing $F^{\ast}$ identifies $F(\tau-) = \lim _ {u \uparrow \tau} F^{\ast}(u) = ℙ[Y \lt \tau]$ and the censored mass $p _ {\tau} := 1 - F^{\ast}(\tau-) = ℙ[Y^{\ast} = \tau] = ℙ[Y \ge \tau]$. If $p _ {\tau} = 0$, then $Y = Y^{\ast}$ $ℙ$-a.s. and $\mu = 𝔼[Y^{\ast}]$ is point-identified; whenever $p _ {\tau} \gt 0$ (even if a true latent $F$ placed all mass $p _ {\tau}$ right at $\tau$), concentrating mass $p _ {\tau}$ at $\tau + c$ ($c \ge 0$) via $F _ {c}(u) := F^{\ast}(u)\mathbb{1}\lbrace u \lt \tau\rbrace + F^{\ast}(\tau-)\mathbb{1}\lbrace\tau \le u \lt \tau + c\rbrace + \mathbb{1}\lbrace u \ge \tau + c\rbrace$ generates the *identical* observable $F _ {c}^{\ast} = F^{\ast}$ while varying $𝔼 _ {F _ {c}}[Y] = 𝔼[Y^{\ast}] + c p _ {\tau}$ across the entire half-line $[𝔼[Y^{\ast}], +\infty)$. (2) *Parametric identification under* $Y \sim \mathrm{N}(\mu, \sigma^{2})$: Requires ${\sigma \gt 0}$ (degenerate $\sigma = 0$ point masses at $\mu _ {1} \gt \tau$ and $\mu _ {2} \gt \tau$ both yield $F^{\ast}(u) = \mathbb{1}\lbrace u \ge \tau\rbrace$); for ${\sigma \gt 0}$, choosing any two points $u _ {1} \lt u _ {2} \lt \tau$ gives $\Phi^{-1}(F^{\ast}(u _ {j})) = (u _ {j} - \mu)/\sigma$ ($j = 1, 2$) since $\Phi : ℝ \to (0, 1)$ is strictly increasing, uniquely recovering $\sigma = \frac{u _ {2} - u _ {1}}{\Phi^{-1}(F^{\ast}(u _ {2})) - \Phi^{-1}(F^{\ast}(u _ {1}))} \gt 0$ and $\mu = u _ {1} - \sigma\Phi^{-1}(F^{\ast}(u _ {1}))$. (3) *Nonparametric quantile identification*: Under the lower quantile $q(\alpha) := \inf\lbrace u \in ℝ : F(u) \ge \alpha\rbrace$ ($\alpha \in (0, 1){}$), $q(\alpha)$ is nonparametrically identified on all distributions for $\alpha \in (0, F^{\ast}(\tau-)] = (0, ℙ[Y \lt \tau]]$ (which equals $(0, ℙ[Y \le \tau]]$ whenever $ℙ[Y = \tau] = 0$, e.g., for continuous $F$; if $ℙ[Y = \tau] \gt 0$ and $F^{\ast}(\tau-) \lt \alpha \le ℙ[Y \le \tau]$, moving the atom from $\tau$ to $\tau + 1$ preserves $F^{\ast}$ while changing $q(\alpha)$ from $\tau$ to $\tau + 1$): indeed, for every $\alpha \in (0, F^{\ast}(\tau-)]$ and $u \ge \tau$ we have $F(u) \ge F(\tau-) = F^{\ast}(\tau-) \ge \alpha$ and $F^{\ast}(u) = 1 \ge \alpha$, while $F(u) = F^{\ast}(u)$ for $u \lt \tau$, so $\lbrace u : F(u) \ge \alpha\rbrace = \lbrace u : F^{\ast}(u) \ge \alpha\rbrace$ and $q(\alpha) = \inf\lbrace u : F^{\ast}(u) \ge \alpha\rbrace$.

**Note.** Section 4.26 Identification. Source passage: Ch_04/Ch_04.md, lines 1555-1576; manuscript p. 108-109.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
