# Probability and Statistics: Random Variables, examples

Records of *Probability and Statistics for Economists* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Example (2.1 coding a coin flip)

**Depends on:** none

**Statement.**
As an example consider a coin flip which has the possible outcome H or T. We can write the outcome numerically by setting the result as $X=1$ if the coin is heads and $X=0$ if the coin is tails. The object $X$ is random since its value depends on the outcome of the coin flip.

**Note.** Section 2.1 Introduction. Source passage: Ch_02/Ch_02.md, lines 11-11; manuscript p. 22.

---

### Example (2.2 coin flip mapping)

**Depends on:** Definition 2.1

**Statement.**
In the coin flip example the function is

$$
    X= \begin{cases}1 & \text { if H} \cr 0 & \text { if T.}\end{cases}
$$

To illustrate, Figure 2.1 illustrates a mapping from the coin flip sample space to the real line, with T mapped to 0 and H mapped to 1. A coin flip may seem overly simple but the structure is identical to any two-outcome application.

*[Figure 2.1: image not reproduced; see manuscript p. 23.]*
Figure 2.1: A Random Variable is a Function

**Note.** Section 2.2 Random Variables. Source passage: Ch_02/Ch_02.md, lines 18-24, 32-33; manuscript p. 22-23.

---

### Example (2.3 binary support)

**Depends on:** Definition 2.1

**Statement.**
We have a defined a random variable $X$ as a real-valued outcome. In most cases $X$ only takes values on a subset of the real line. Take, for example, a coin flip coded as 1 for heads and 0 for tails. This only takes the values 0 and 1. It is an example of what we call a discrete distribution.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 30-30; manuscript p. 22.

---

### Example (2.3 coin and die supports)

**Depends on:** Definition 2.2

**Statement.**
Most discrete sets in applications are non-negative integers. For example, in a coin flip $\mathscr{X}=\{0,1\}$ and in a roll of a die $\mathscr{X}=\{1,2,3,4,5,6\}$.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 37-37; manuscript p. 23.

---

### Example (2.3 coin flip probabilities)

**Depends on:** Definition 2.4

**Statement.**
Take, for example, a coin flip with probability $p$ of heads. The support is $\mathscr{X}=\{0,1\}=\left\{\tau_{0}, \tau_{1}\right\}$. The probability mass function takes the values $\pi_{0}=1-p$ and $\pi_{1}=p$.

**Note (addendum).** Mathematical completion: Valid probabilities require $p \in [0, 1]$, and the minimal support in Definition 2.3 equals $\{0, 1\}$ strictly when ${0} < p < 1$ (`Definition (3.2 Bernoulli distribution)`; at the degenerate boundary values $p = 0$ and $p = 1$, the support collapses to $\{0\}$ and $\{1\}$, respectively).

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 47-47; manuscript p. 23.

---

### Example (2.3 fair die probabilities)

**Depends on:** Definition 2.4

**Statement.**
Take a fair die. The support is $\mathscr{X}=\{1,2,3,4,5,6\}=\left\{\tau_{j}: j=1, \ldots, 6\right\}$ with probability mass function $\pi_{j}=1 / 6$ for $j=1, \ldots, 6$.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 49-49; manuscript p. 23.

---

### Example (2.3 Poisson probability masses)

**Depends on:** Definition 2.4

**Statement.**
An example of a countably infinite discrete random variable is

$$
    \mathbb{P}[X=k]=\frac{e^{-1}}{k!}, \quad k=0,1,2, \ldots . \tag{2.1}
$$

This is a valid probability function since $e=\sum_{k=0}^{\infty} 1 / k!$. The support is $\mathscr{X}=\{0,1,2, \ldots\}$ with probability mass function $\pi_{j}=e^{-1} /(j!)$ for $j \geq 0$. (This a special case of the Poisson distribution which will be defined in Section 3.6.)

It can be useful to plot a probability mass function as a bar graph to visualize the relative frequency of occurrence. Figure 2.2(a) displays the probability mass function for the distribution (2.1). The height of each bar is the the probability $\pi_{j}$ at the support point. While the distribution is countably infinite the probabilities are negligible for $k \geq 6$ so we have plotted the probability mass function for $k \leq 5$. You can see that the probabilities for $k=0$ and $k=1$ are about 0.37, that for $k=2$ about 0.18, for $k=3$ is 0.06 and for $k=4$ the probability is 0.015.

**Note (addendum).** Mathematical completion: Unit normalization follows from the Maclaurin series $e^{1} = \sum_{k=0}^{\infty}1/k!$ (Definition A.10), giving $\sum_{k=0}^{\infty}\pi_{k} = e^{-1}\sum_{k=0}^{\infty}1/k! = 1$ with $\pi_{k} > 0$ for every integer $k \ge 0$ (`Definition (3.6 Poisson distribution)` at $\lambda = 1$). Exact values for the plotted bars are $\pi_{0} = \pi_{1} = e^{-1} \approx 0.3679$, $\pi_{2} = e^{-1}/2 \approx 0.1839$, $\pi_{3} = e^{-1}/6 \approx 0.0613$, $\pi_{4} = e^{-1}/24 \approx 0.0153$, $\pi_{5} = e^{-1}/120 \approx 0.0031$, and omitted tail probability $\mathbb{P}[X \ge 6] = 1 - \sum_{k=0}^{5}\pi_{k} \approx 0.000594$.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 51-59; manuscript p. 23-24.

---

### Example (2.3 years of education)

**Depends on:** Definition 2.4

**Statement.**
To illustrate using a real-world example, Figure 2.2(b) displays the probability mass function for the years of education ${ }^{1}$ among U.S. wage earners in 2009. You can see that the highest probability occurs at 12 years of education (about 27\%) and second highest at 16 years (about 23\%)

*[Figure 2.2: image not reproduced; see manuscript p. 24.]*
(a) Poisson    (b) Education
Figure 2.2: Probability Mass Functions

${ }^{1}$ Here, *education* is defined as years of schooling beyond kindergarten. A high school graduate has *education*=12, a college graduate has *education*=16, a Master's degree has *education*=18, and a professional degree (medical, law or PhD) has *education*=20.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 61-65, 1542-1542; manuscript p. 24.

---

### Example (2.4 squaring three support points)

**Depends on:** Definition 2.4

**Statement.**
As an example suppose that the support of $X$ is $\{-1, 0, 1\}$ and $Y=X^{2}$. Then the support for $Y$ is $\{0, 1\}$. Since both $-1$ and ${1}$ are mapped to 1, the probability mass function for $Y$ inherits the sum of these two probabilities. That is, the probability mass function for $Y$ is

$$
    \begin{aligned}
    & \pi_{Y}(0)=\pi_{X}(0) \cr
    & \pi_{Y}(1)=\pi_{X}(-1)+\pi_{X}(1) .
    \end{aligned}
$$

**Note.** Section 2.4 Transformations. Source passage: Ch_02/Ch_02.md, lines 77-84; manuscript p. 25.

---

### Example (2.5 Bernoulli expectation)

**Depends on:** Definition 2.5

**Statement.**
**Example**: $X=1$ with probability $p$ and $X=0$ with probability ${1}-p$. Its expected value is

$$
    \mathbb{E}[X]=0 \times(1-p)+1 \times p=p .
$$

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 108-112; manuscript p. 25.

---

### Example (2.5 fair die expectation)

**Depends on:** Definition 2.5

**Statement.**
**Example**: Fair die throw

$$
    \mathbb{E}[X]=1 \times \frac{1}{6}+2 \times \frac{1}{6}+3 \times \frac{1}{6}+4 \times \frac{1}{6}+5 \times \frac{1}{6}+6 \times \frac{1}{6}=\frac{7}{2} .
$$

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 114-118; manuscript p. 25.

---

### Example (2.5 Poisson expectation)

**Depends on:** Definition 2.5

**Statement.**
**Example**: $\mathbb{P}[X=k]=\frac{e^{-1}}{k!}$ for non-negative integer $k$.

$$
    \mathbb{E}[X]=\sum_{k=0}^{\infty} k \frac{e^{-1}}{k!}=0+\sum_{k=1}^{\infty} k \frac{e^{-1}}{k!}=\sum_{k=1}^{\infty} \frac{e^{-1}}{(k-1)!}=\sum_{k=0}^{\infty} \frac{e^{-1}}{k!}=1 .
$$

**Note (addendum).** Mathematical completion: Because every support value $k \ge 0$ is nonnegative, absolute convergence in Definition 2.5 holds automatically once the series converges; dropping the $k = 0$ term and re-indexing $m = k - 1 \ge 0$ via Definition A.10 ($\sum_{m=0}^{\infty}1/m! = e$) yields $\mathbb{E}[X] = e^{-1}\sum_{m=0}^{\infty}1/m! = 1$ (`Result (3.6 Poisson moments)` at $\lambda = 1$).

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 120-124; manuscript p. 25.

---

### Example (2.5 years of education)

**Depends on:** Definition 2.5

**Statement.**
**Example**: Years of Education. For the probability distribution displayed in Figure 2.2(c) the expected value is

$$
    \begin{gathered}
    \mathbb{E}[X]=8 \times 0.027+9 \times 0.011+10 \times 0.011+11 \times 0.026+12 \times 0.274 \cr
    +13 \times 0.182+14 \times 0.111+16 \times 0.229+18 \times 0.092+20 \times 0.037=13.9 .
    \end{gathered}
$$

Thus the average number of years of education is about 14.

**Note (printed slip).** The example cites Figure 2.2(c). Figure 2.2 has only panels (a) and (b); the education distribution is Figure 2.2(b).

**Note (addendum).** Mathematical completion: The ten displayed probabilities sum to ${1.000}$, and evaluating the ten displayed rounded products exactly gives ${0.216} + 0.099 + 0.110 + 0.286 + 3.288 + 2.366 + 1.554 + 3.664 + 1.656 + 0.740 = 13.979$ (which rounds to ${14.0}$ at one decimal place; the printed ${13.9}$ reflects computation from the unrounded underlying CPS distribution including small shares below ${8}$ years of schooling, matching `Example (2.16 years of education)`).

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 126-135; manuscript p. 26.

---

### Example (2.6 St. Petersburg Paradox)

**Depends on:** Definition 2.5

**Statement.**
As an example, suppose that $X$ has support points $2^{k}$ for $k=1,2, \ldots$ and has probability mass function $\pi_{k}=2^{-k}$. This is a valid probability function since

$$
    \sum_{k=1}^{\infty} \pi_{k}=\sum_{k=1}^{\infty} \frac{1}{2^{k}}=\frac{1}{2}+\frac{1}{4}+\frac{1}{8}+\cdots=1 .
$$

The expected value is

$$
    \mathbb{E}[X]=\sum_{k=1}^{\infty} 2^{k} \pi_{k}=\sum_{k=1}^{\infty} 2^{k} 2^{-k}=\infty .
$$

This example is known as the **St. Petersburg Paradox** and corresponds to a bet. Toss a fair coin $K$ times until a heads appears. Set the payout as $X=2^{K}$. This means that a player is paid \$2 if $K=1$, \$4 if $K=2$, \$8 if $K=3$, etc. The payout has infinite expectation, as shown above. This game has been called a paradox because few individuals are willing to pay a high price to receive this random payout, despite the fact that the expected value is infinite ${ }^{2}$.

The probability mass function for this payout is displayed in Figure 2.3. You can see how the probability decays slowly in the right tail. Recalling the property of the expected value as equal to the center of mass, this means that if we imagine an infinitely-long board with the probability mass function of Figure 2.3 as weights, there would be no position where you could put a fulcrum such that the board balances. Regardless of where the fulcrum is placed, the board will tilt to the right. The small but increasingly distantly-placed probability mass points dominate.

*[Figure 2.3: image not reproduced; see manuscript p. 27.]*
Figure 2.3: St. Petersburg Paradox

${ }^{2}$ Economists should realize that there is no paradox once you introduce concave utility. If utility is $u(x)=x^{1 / 2}$ then the expected utility of the bet is $\sum_{k=1}^{\infty} 2^{-k / 2}=2^{-1 / 2} /\left(1-2^{-1 / 2}\right) \simeq 2.41$. The value of the bet (certainty equivalence) is $\$ 5.83$, for this also yields a utility of 2.41.

**Note (addendum).** Mathematical completion: In Footnote 2, applying Definition 2.6 to $u(x) = x^{1/2}$ with $\tau_{k} = 2^{k}$ and $\pi_{k} = 2^{-k}$ yields $\mathbb{E}[u(X)] = \sum_{k=1}^{\infty}(2^{k})^{1/2}2^{-k} = \sum_{k=1}^{\infty}(2^{-1/2})^{k} = \frac{2^{-1/2}}{1 - 2^{-1/2}} = \sqrt{2} + 1 \approx 2.4142$, a convergent geometric series with ratio $r = 2^{-1/2} \in (0, 1)$, and solving $u(c) = c^{1/2} = \mathbb{E}[u(X)]$ gives the exact certainty equivalent $c = (\sqrt{2} + 1)^{2} = 3 + 2\sqrt{2} \approx 5.8284$ ($\$5.83$). Note also Menger's observation that concave utility resolves all variants of the paradox only if $u$ is bounded above: since $x^{1/2}$ is unbounded, escalating payouts to $\widetilde{\tau}_{k} = 2^{2k}$ restores $\mathbb{E}[\widetilde{X}^{1/2}] = \sum_{k=1}^{\infty}2^{k}2^{-k} = \infty$.

**Note.** Section 2.6 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 175-192, 1544-1544; manuscript p. 26-27.

---

### Example (2.6 undefined St. Petersburg expectation)

**Depends on:** Definition 2.5, Example (2.6 St. Petersburg Paradox)

**Statement.**
The above example is a non-convergent case where the expectation is infinite. In some non-convergent cases the expectation is undefined. Suppose that we modify the payout of the St. Petersburg bet so that the support points are $2^{k}$ and $-2^{k}$ each with probability $\pi_{k}=2^{-k-1}$. Then the expected value is

$$
    \mathbb{E}[X]=\sum_{k=1}^{\infty} 2^{k} \pi_{k}-\sum_{k=1}^{\infty} 2^{k} \pi_{k}=\sum_{k=1}^{\infty} \frac{1}{2}-\sum_{k=1}^{\infty} \frac{1}{2}=\infty-\infty .
$$

This series is not convergent but also neither $+\infty$ nor $-\infty$. (It is tempting but incorrect to guess that the two infinite sums cancel.) In this case we say that the expectation is **not defined** or **does not exist**.

**Note (addendum).** Mathematical completion: First verify unit total mass on $\mathscr{X} = \{\pm 2^{k} : k \ge 1\}$: $\sum_{k=1}^{\infty}(\pi(2^{k}) + \pi(-2^{k})) = \sum_{k=1}^{\infty}(2^{-k-1} + 2^{-k-1}) = \sum_{k=1}^{\infty}2^{-k} = 1$. In the positive/negative decomposition of Definition 2.23 (`MeasureTheory.lintegral` in Mathlib), $I_{1} = \mathbb{E}[X^{+}] = \sum_{k=1}^{\infty}2^{k}2^{-k-1} = +\infty$ and $I_{2} = -\mathbb{E}[X^{-}] = -\sum_{k=1}^{\infty}2^{k}2^{-k-1} = -\infty$, so $\mathbb{E}[X]$ is undefined even though $X$ is symmetric about ${0}$ ($-X \stackrel{d}{=} X$) and symmetric partial sums vanish.

**Note.** Section 2.6 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 194-198; manuscript p. 27-28.

---

### Example (2.6 insuring a random loss)

**Depends on:** Definition 2.5

**Statement.**
The lack of finiteness of the expected value can make economic transactions difficult. Suppose that $X$ is loss due to an unexpected severe event, such as fire, tornado, or earthquake. With high probability $X=0$. With with low probability $X$ is positive and quite large. In these contexts risk adverse economic agents seek insurance. An ideal insurance contract compensates fully for a random loss $X$. In a market with no asymmetries or frictions, insurance companies offer insurance contracts with the premium set to equal the expected loss $\mathbb{E}[X]$. However, when the loss is not finite this is impossible so such contracts are infeasible.

**Note.** Section 2.6 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 200-200; manuscript p. 28.

---

### Example (2.7 Poisson and education CDFs)

**Depends on:** Definition 2.7, Result (2.7 discrete distribution function)

**Statement.**
Figure 2.4 displays the distribution functions for the two examples displayed in Figure 2.2.

You can see how each distribution function is a step function with steps at the support points. The size of the jumps are varied since the probabilities of the support points are unequal.

*[Figure 2.4: image not reproduced; see manuscript p. 29.]*
(a) Poisson    (b) Education
Figure 2.4: Discrete Distribution Functions

**Note.** Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 220-222, 233-235; manuscript p. 28-29.

---

### Example (2.8 uniform distribution)

**Depends on:** Definition 2.8, Theorem 2.2

**Statement.**
**Example**: Uniform Distribution

$$
    F(x)=\left\{\begin{array}{cc}
    0 & x<0 \cr
    x & 0 \leq x \leq 1 \cr
    1 & x>1 .
    \end{array}\right.
$$

The function $F(x)$ is globally continuous, limits to zero as $x \rightarrow-\infty$ and limits to 1 as $x \rightarrow \infty$. Therefore it satisfies the properties of a CDF.

**Note (addendum).** Mathematical completion: Verifying Theorem 2.2 also requires checking part 1 of Theorem 2.2 (monotonicity): $F$ is constant (${0}$) on $(-\infty, 0)$, strictly increasing ($x$) on $[0, 1]$, and constant (${1}$) on $(1, \infty)$ with matching boundary values $F(0) = 0$ and $F(1) = 1$, so $F$ is non-decreasing on all of $\mathbb{R}$ (`Definition (3.8 uniform distribution)`).

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 245-255; manuscript p. 29.

---

### Example (2.8 exponential distribution)

**Depends on:** Definition 2.8, Theorem 2.2

**Statement.**
**Example**: Exponential Distribution.

$$
    F(x)=\left\{\begin{array}{cc}
    0 & x<0 \cr
    1-\exp (-x) & x \geq 0 .
    \end{array}\right.
$$

The function $F(x)$ is globally continuous, limits to zero as $x \rightarrow-\infty$ and limits to 1 as $x \rightarrow \infty$. Therefore it satisfies the properties of a CDF.

**Note (addendum).** Mathematical completion: Verifying Theorem 2.2 also requires checking part 1 of Theorem 2.2 (monotonicity): $F(x) = 0$ on $(-\infty, 0)$, $F(0) = 1 - e^{0} = 0$, and $F'(x) = \exp(-x) > 0$ on $(0, \infty)$, so $F$ is non-decreasing (as well as continuous, hence right-continuous) on all of $\mathbb{R}$ (`Definition (3.9 exponential distribution)`).

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 257-266; manuscript p. 29-30.

---

### Example (2.8 hourly wages)

**Depends on:** Definition 2.7, Definition 2.8

**Statement.**
**Example**: Hourly Wages. As a real-world example, Figure 2.5 displays the distribution function for hourly wages in the U.S. in 2009, plotted over the range [\$0,\$60]. The function is continuous and everywhere increasing. This is because wage rates are dispersed. Marked with arrows are the values of the distribution function at \$10 increments from \$10 to \$50. This is read as follows. The distribution function at \$10 is 0.14. Thus 14\% of wages are less than or equal to \$10. The distribution function at \$20 is 0.54. Thus 54\% of the wages are less than or equal to \$20. Similarly, the distribution at \$30, \$40, and \$50 are 0.78, 0.89, and 0.94.

*[Figure 2.5: image not reproduced; see manuscript p. 30.]*
Figure 2.5: Distribution Function – U.S. Wages

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 268-271; manuscript p. 30.

---

### Example (2.8 probabilities of wage intervals)

**Depends on:** Result (2.8 interval probability), Example (2.8 hourly wages)

**Statement.**
For example, the probability that a random person's wage is between \$10 and \$20 is ${0.54}-0.14=0.30$. Similarly, the probability that their wage is in the interval [\$40,\$50] is $94 \%-89 \%=5 \%$.

**Note (printed slip).** The probability that a wage lies between 10 and 20 dollars is printed as 0.54 − 0.14 = 0.30. The difference is 0.40.

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 274-274; manuscript p. 30.

---

### Example (2.9 exponential quantiles)

**Depends on:** Definition (2.9 quantiles and percentiles)

**Statement.**
**Example**: Exponential Distribution. $F(x)=1-\exp (-x)$ for $x \geq 0$. To find a quantile $q(\alpha)$ set $\alpha=1-\exp (-x)$ and solve for $x$, thus $x=-\log (1-\alpha)$. For example the 0.9 quantile is $-\log (1-0.9) \simeq 2.3$, the 0.5 quantile is $-\log (1-0.5) \simeq 0.7$.

**Note (addendum).** Mathematical completion: With $F(x) = 0$ for $x < 0$ (`Example (2.8 exponential distribution)`), $F$ maps $[0, \infty)$ strictly increasingly onto $[0, 1)$, so $q(\alpha) = -\log(1 - \alpha) \in (0, \infty)$ is the unique finite $\alpha$-quantile for every $\alpha \in (0, 1)$ (while at $\alpha = 1$, $-\log(1 - \alpha) = +\infty \notin \mathbb{R}$); exact values are $q(0.9) = \log 10 \approx 2.3026$ and median $q(0.5) = \log 2 \approx 0.6931$ (compare `hansen_2022_econometrics :: Definition (2.2 quantiles and percentiles)`).

**Note.** Section 2.9 Quantiles. Source passage: Ch_02/Ch_02.md, lines 317-317; manuscript p. 31.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (2.9 hourly wage quartiles)

**Depends on:** Definition (2.9 quantiles and percentiles)

**Statement.**
**Example**: Hourly Wages. Figure 2.6 displays the distribution function for hourly wages. From the points 0.25, 0.50, and 0.75 on the y-axis lines are drawn to the distribution function and then to the x-axis with arrows. These are the quartiles of the wage distribution, and are \$12.82, \$18.88, and \$28.35. The interpretation is that 25\% of wages are less than or equal to \$12.82, 50\% of wages are less than or equal to \$18.88, and 75\% are less than or equal to \$28.35.

*[Figure 2.6: image not reproduced; see manuscript p. 32.]*
Figure 2.6: Quantile Function – U.S. Wages

**Note.** Section 2.9 Quantiles. Source passage: Ch_02/Ch_02.md, lines 319-319, 329-330; manuscript p. 31-32.

---

### Example (2.10 uniform density)

**Depends on:** Definition 2.9, Theorem 2.3

**Statement.**
**Example**: Uniform Distribution. $F(x)=x$ for $0 \leq x \leq 1$. The density is

$$
    f(x)=\frac{d}{d x} F(x)=\frac{d}{d x} x=1
$$

on for $0 \leq x \leq 1$, 0 elsewhere. This density function is non-negative and satisfies

$$
    \int_{-\infty}^{\infty} f(x) d x=\int_{0}^{1} 1 d x=1
$$

and so satisfies the properties of a density function.

**Note (addendum).** Mathematical completion: Strictly speaking, $F(x)$ is not two-sided differentiable at the corners $x = 0$ ($F'_{-}(0) = 0 \ne 1 = F'_{+}(0)$) and $x = 1$ ($F'_{-}(1) = 1 \ne 0 = F'_{+}(1)$). Because a probability density in $F(x) = \int_{-\infty}^{x}f(u)\,du$ is determined only up to Lebesgue-null sets (Definition 2.9; Bass (2024, Corollary 8.3)) and $\{0, 1\}$ has Lebesgue measure zero, setting $f(x) = 1$ on $[0, 1]$ or on $(0, 1)$ (and ${0}$ elsewhere) defines the exact same $U[0, 1]$ distribution.

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 345-357; manuscript p. 32-33.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Example (2.10 exponential density)

**Depends on:** Definition 2.9, Theorem 2.3, Result (2.10 interval probability from a density)

**Statement.**
**Example**: Exponential Distribution. $F(x)=1-\exp (-x)$ for $x \geq 0$. The density is

$$
    f(x)=\frac{d}{d x} F(x)=\frac{d}{d x}(1-\exp (-x))=\exp (-x)
$$

on $x \geq 0$, 0 elsewhere. This density function is non-negative and satisfies

$$
    \int_{-\infty}^{\infty} f(x) d x=\int_{0}^{\infty} \exp (-x) d x=1
$$

and so satisfies the properties of a density function. We can use it for probability calculations. For example

$$
    \mathbb{P}[1 \leq X \leq 2]=\int_{1}^{2} \exp (-x) d x=\exp (-1)-\exp (-2) \simeq 0.23.
$$

**Note (addendum).** Mathematical completion: At the boundary point $x = 0$, $F(x)$ has left derivative $F'_{-}(0) = 0$ and right derivative $F'_{+}(0) = 1$, so $F$ is differentiable on $\mathbb{R} \setminus \{0\}$ rather than at $x = 0$; since $\{0\}$ has Lebesgue measure zero, setting $f(0) = 1$ (on $x \ge 0$) or $f(0) = 0$ (on $x > 0$) yields identical integrals $F(x) = \int_{-\infty}^{x}f(u)\,du$ for all $x \in \mathbb{R}$.

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 359-375; manuscript p. 33.

---

### Example (2.10 hourly wage density)

**Depends on:** Definition 2.9, Result (2.10 interval probability from a density)

**Statement.**
**Example**: Hourly Wages. Figure 2.7 plots the density of U.S. hourly wages.

*[Figure 2.7: image not reproduced; see manuscript p. 33.]*
Figure 2.7: Density Function for Wage Distribution

The way to interpret the density function is as follows. The regions where the density $f(x)$ is relatively high are the regions where $X$ has relatively high likelihood of occurrence. The regions where the density is relatively small are the regions where $X$ has relatively low likelihood. The density declines to zero in the tails – this is a necessary consequence of the property that the density function is integrable. Areas underneath the density are probabilities. For example, in Figure 2.7 the shaded region is for ${20}<X<30$. This region has area of 0.24, corresponding to the fact that the probability that a wage is between \$20 and \$30 is 0.24. The density has a single peak around \$15. This is the **mode** of the distribution.

The wage density has an asymmetric shape. The left tail has a steeper slope than the right tail, which drops off more slowly. This asymmetry is called **skewness**. This is commonly observed in earnings and wealth distributions. It reflects the fact that there is a small but meaningful probability of a very high wage relative to the general population.

**Note (addendum).** Mathematical completion: The parenthetical claim that '$f(x)$ declines to zero in the tails' ($\lim_{\vert x\vert\to\infty}f(x) = 0$) is a necessary consequence of integrability is false in general: a continuous (even $C^{\infty}$) density $f \ge 0$ with $\int_{-\infty}^{\infty}f(x)\,dx = 1$ can fail to vanish at infinity, for instance by placing narrow triangular spikes of height ${1}$ and base width $2^{1-n}$ (area $2^{-n}$) centered at each integer $n \ge 1$, which satisfies $\int_{-\infty}^{\infty}f(x)\,dx = \sum_{n=1}^{\infty}2^{-n} = 1$ while $\limsup_{x\to\infty}f(x) = 1 \ne 0$. Integrability alone implies vanishing tail probability $\lim_{T\to\infty}\int_{\vert x\vert\ge T}f(x)\,dx = 0$ and $\liminf_{\vert x\vert\to\infty}f(x) = 0$; concluding $\lim_{\vert x\vert\to\infty}f(x) = 0$ additionally requires a regularity condition such as eventual monotonicity in the tails or uniform continuity of $f$ on $\mathbb{R}$ (Barbălat's lemma).

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 377-384; manuscript p. 33-34.

---

### Example (2.11 transformed supports)

**Depends on:** Definition 2.10

**Statement.**
First consider the support. If $\mathscr{X}$ is the support of $X$, and $g: \mathscr{X} \rightarrow \mathscr{Y}$ then $\mathscr{Y}$ is the support of $Y$. For example, if $X$ has support $[0,1]$ and $g(x)=1+2 x$ the support for $Y=g(X)$ is $[1,3]$. If $X$ has support $\mathbb{R}_{+}$ and $g(x)=\log x$ then $Y=g(X)$ has support $\mathbb{R}$.

**Note (addendum).** Mathematical completion: Here $\mathscr{Y}$ must be the *image* $g(\mathscr{X})$ (surjective onto $\mathscr{Y}$), and under the closed topological support convention $\operatorname{supp}(\mathbb{P}_{Y}) = \overline{g(\operatorname{supp}(\mathbb{P}_{X}))}$ when $g$ is continuous on $\operatorname{supp}(\mathbb{P}_{X})$ (since continuous images of noncompact closed sets need not be closed, e.g., $g(x) = e^{-x}$ maps $[0, \infty)$ onto $(0, 1]$ with topological support $[0, 1]$). Also, in the second example $g(x) = \log x$ requires strictly positive inputs $x \in (0, \infty)$, so $\mathbb{R}_{+}$ here denotes $(0, \infty)$ (or ${0}$ is excluded as a probability-zero boundary point).

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 394-394; manuscript p. 34.

---

### Example (2.11 scaled exponential density)

**Depends on:** Theorem 2.4

**Statement.**
**Example**: $f_{X}(x)=\exp (-x)$ for $x \geq 0$. Set $Y=\lambda X$ for some $\lambda>0$. This means $g(x)=\lambda x$. $Y$ has support $\mathscr{Y}=[0, \infty)$. The function $g(x)$ is monotonically increasing with inverse function $h(y)=y / \lambda$. The Jacobian is the derivative

$$
    J(y)=\left\vert\frac{d}{d y} h(y)\right\vert=\frac{1}{\lambda} .
$$

the density of $Y$ is

$$
    f_{Y}(y)=f_{X}\left(g^{-1}(y)\right) J(y)=\exp \left(-\frac{y}{\lambda}\right) \frac{1}{\lambda}
$$

for $y \geq 0$. This is a valid density since

$$
    \int_{0}^{\infty} f_{Y}(y) d y=\int_{0}^{\infty} \exp \left(-\frac{y}{\lambda}\right) \frac{1}{\lambda} d y=\int_{0}^{\infty} \exp (-x) d x=1
$$

where the second equality makes the change of variables $x=y / \lambda$.

**Note (addendum).** Mathematical completion: Implicitly $f_{X}(x) = 0$ for $x < 0$ and $f_{Y}(y) = 0$ for $y < 0$ (`Definition (3.9 exponential distribution)`); restricting to the open probability-${1}$ half-lines $\mathscr{X} = \mathscr{Y} = (0, \infty)$ ensures two-sided differentiability of $h(y) = y/\lambda$ and $F_{X}$ in Theorem 2.4, while $\{0\}$ has Lebesgue measure zero.

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 464-482; manuscript p. 35.

---

### Example (2.11 negative log uniform)

**Depends on:** Theorem 2.4

**Statement.**
**Example**: $f_{X}(x)=1$ for $0 \leq x \leq 1$. Set $Y=g(X)$ where $g(x)=-\log (x)$. Since $X$ has support $[0,1]$, $Y$ has support $\mathscr{Y}=(0, \infty)$. The function $g(x)$ is monotonically decreasing with inverse function

$$
    h(y)=g^{-1}(y)=\exp (-y) .
$$

Take the derivative to obtain the Jacobian:

$$
    J(y)=\left\vert\frac{d}{d y} h(y)\right\vert=\vert-\exp (-y)\vert=\exp (-y) .
$$

Notice that $f_{X}\left(g^{-1}(y)\right)=1$ for $y \geq 0$. We find that the density of $Y$ is

$$
    f_{Y}(y)=f_{X}\left(g^{-1}(y)\right) J(y)=\exp (-y)
$$

for $y \geq 0$. This is the exponential density. We have shown that if $X$ is uniformly distributed, then $Y=-\log (X)$ has an exponential distribution.

**Note (addendum).** Mathematical completion: On the closed interval $[0, 1]$, $g(0) = -\log 0$ is undefined and $g(1) = 0$; restricting $X \sim U[0, 1]$ to the open interval $\mathscr{X} = (0, 1)$ (which carries probability ${1}$ since $\mathbb{P}[X \in \{0, 1\}] = 0$) makes $g : (0, 1) \to (0, \infty)$ a smooth strictly decreasing bijection satisfying Theorem 2.4, and since $\{0\}$ has Lebesgue measure zero, $f_{Y}(y) = e^{-y}$ on $y > 0$ and on $y \ge 0$ (zero for $y < 0$) define the same exponential distribution (`Result (3.9 negative log of a uniform variable)`).

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 484-502; manuscript p. 35.

---

### Example (2.11 probability integral transformation)

**Depends on:** Definition 2.7, Definition 2.9

**Statement.**
**Example**: Let $X$ have any continuous and invertible (strictly increasing) CDF $F_{X}(x)$. Define the random variable $Y=F_{X}(X)$. $Y$ has support $\mathscr{Y}=[0,1]$. The CDF of $Y$ is

$$
    \begin{aligned}
    F_{Y}(y) & =\mathbb{P}[Y \leq y] \cr
    & =\mathbb{P}\left[F_{X}(X) \leq y\right] \cr
    & =\mathbb{P}\left[X \leq F_{X}^{-1}(y)\right] \cr
    & =F_{X}\left(F_{X}^{-1}(y)\right) \cr
    & =y
    \end{aligned}
$$

on $[0, 1]$. Taking the derivative we find the PDF

$$
    f_{Y}(y)=\frac{d}{d y} y=1 .
$$

This is the density function of a $U[0,1]$ random variable. Thus $Y \sim U[0,1]$.

The transformation $Y=F_{X}(X)$ is known as the **Probability Integral Transformation**. The fact that this transformation renders $Y$ to be uniformly distributed regardless of the initial distribution $F_{X}$ is quite wonderful.

**Note (addendum).** Mathematical completion: (1) Even in the printed invertible case, $F_{X}^{-1}(y)$ is defined in $\mathbb{R}$ for $y \in (0, 1)$ (since $F_{X}(x) \in (0, 1)$ for all $x \in \mathbb{R}$ when $X$ has unbounded support like $\mathrm{N}(0, 1)$), giving $F_{Y}(y) = y$ on $(0, 1)$, while $0 \le F_{X}(X) \le 1$ gives $F_{Y}(y) = 0$ for $y < 0$, $F_{Y}(y) = 1$ for $y \ge 1$, and right-continuity gives $F_{Y}(0) = \lim_{y\downarrow 0}y = 0$. (2) Crucially, *invertibility (strict increasingness) of $F_{X}$ is unnecessary*: $Y = F_{X}(X) \sim U[0, 1]$ holds for *every* continuous CDF $F_{X}$ (Definition 2.8), even with flat plateaus or singular support (such as the Cantor CDF in Bass (2024, Example 4.11)). Proof: Fix $y \in (0, 1)$ and let $S_{y} := \{x \in \mathbb{R} : F_{X}(x) \le y\}$; by parts 2–3 of Theorem 2.2, $S_{y}$ is nonempty and bounded above, so $b_{y} := \sup S_{y} \in \mathbb{R}$ is finite. Monotonicity and continuity of $F_{X}$ at $b_{y}$ imply $F_{X}(b_{y}) = y$ and $S_{y} = (-\infty, b_{y}]$, whence $F_{Y}(y) = \mathbb{P}[F_{X}(X) \le y] = \mathbb{P}[X \in S_{y}] = \mathbb{P}[X \le b_{y}] = F_{X}(b_{y}) = y$ for all $y \in (0, 1)$. (3) Conversely, continuity of $F_{X}$ *is* necessary for $F_{X}(X) \sim U[0, 1]$ (unlike the inverse quantile transform $F_{X}^{-1}(U) \sim F_{X}$ in Bass (2024, Proposition 21.2) and Davidson (1994, Theorem 8.5), which holds for all CDFs): if $F_{X}$ has a jump $\mathbb{P}[X = x_{0}] = p > 0$, then $\mathbb{P}[Y = F_{X}(x_{0})] \ge \mathbb{P}[X = x_{0}] = p > 0$, so $Y$ has an atom and cannot be $U[0, 1]$.

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 504-524; manuscript p. 36.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (2.11 log wage density)

**Depends on:** Theorem 2.4, Example (2.10 hourly wage density)

**Statement.**
**Example**: Let $f_{X}(x)$ be the density function of wages from Figure 2.7. Let $Y=\log (X)$. If $X$ has support on $\mathbb{R}_{+}$ then $Y$ has support on $\mathbb{R}$. The inverse function is $h(y)=\exp (y)$ and Jacobian is $\exp (y)$. The density of $Y$ is $f_{Y}(y)=f_{X}(\exp (y)) \exp (y)$. It is displayed in Figure 2.8. This density is more symmetric and less skewed than the density of wages in levels.

*[Figure 2.8: image not reproduced; see manuscript p. 37.]*
Figure 2.8: Density Function for Log Wage Distribution

**Note (addendum).** Mathematical completion: Requires strictly positive wages $\mathbb{P}[X > 0] = 1$ (reading $\mathbb{R}_{+} = (0, \infty)$ so $\log(X)$ is well-defined and $g : (0, \infty) \to \mathbb{R}$ is a strictly increasing $C^{\infty}$ bijection in Theorem 2.4); compare `Definition (3.22 lognormal distribution)` and companion `hansen_2022_econometrics :: Result (2.4 percentage differences and logarithms)`.

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 526-526, 562-563; manuscript p. 36-37.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (2.12 square of standard normal)

**Depends on:** Result (2.12 density of a squared variable)

**Statement.**
To further the example, suppose that $f_{X}(x)=\frac{1}{\sqrt{2 \pi}} \exp \left(-x^{2} / 2\right)$ (the standard normal density). It follows that the density of $Y=X^{2}$ is

$$
    f_{Y}(y)=\frac{1}{\sqrt{2 \pi y}} \exp (-y / 2)
$$

for $y \geq 0$. This is known as the chi-square density with 1 degree of freedom, written $\chi_{1}^{2}$. We have shown that if $X$ is standard normal then $Y=X^{2}$ is $\chi_{1}^{2}$.

**Note (addendum).** Mathematical completion: Because $(2\pi y)^{-1/2}\exp(-y/2) \to +\infty$ as $y \downarrow 0$, the $\chi_{1}^{2}$ density formula is defined on the open half-line $y > 0$ (with $f_{Y}(y) = 0$ for $y \le 0$), rather than at $y = 0$; the improper singularity $y^{-1/2}$ near ${0}$ is Lebesgue integrable since $\int_{0}^{1}y^{-1/2}\,dy = 2 < \infty$ and $\int_{0}^{\infty}f_{Y}(y)\,dy = \lim_{y\to\infty}F_{Y}(y) - F_{Y}(0) = 1$, matching `Definition (3.16 chi-square distribution)` at $r = 1$ via $\Gamma(1/2) = \sqrt{\pi}$ (Theorem A.28; see also Davidson (1994, Example 8.16)).

**Note.** Section 2.12 Non-Monotonic Transformations. Source passage: Ch_02/Ch_02.md, lines 554-560; manuscript p. 36.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (2.13 uniform expectation)

**Depends on:** Definition 2.11

**Statement.**
**Example**: $f(x)=1$ on $0 \leq x \leq 1$.

$$
    \mathbb{E}[X]=\int_{0}^{1} x d x=\frac{1}{2}.
$$

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 579-583; manuscript p. 37.

---

### Example (2.13 exponential expectation)

**Depends on:** Definition 2.11

**Statement.**
**Example**: $f(x)=\exp (-x)$ on $x \geq 0$. We can show that $\mathbb{E}[X]=1$. Calculation takes two steps. First,

$$
    \mathbb{E}[X]=\int_{0}^{\infty} x \exp (-x) d x.
$$

Apply integration by parts with $u=x$ and $v=\exp (-x)$. We find

$$
    \mathbb{E}[X]=\int_{0}^{\infty} \exp (-x) d x=1.
$$

Thus $\mathbb{E}[X]=1$ as stated.

**Note (printed slip).** The text says to integrate by parts with u = x and v = exp(−x). In the formula ∫ u dv = uv − ∫ v du the factor exp(−x) dx is dv, so v = −exp(−x). The boundary term is then zero and E[X] equals the integral of exp(−x) over x ≥ 0, as displayed.

**Note (addendum).** Mathematical completion: Rigorously on $[0, \infty)$, improper integration by parts (Theorem A.21) evaluates $\lim_{b\to\infty}(\int_{0}^{b}xe^{-x}\,dx) = \lim_{b\to\infty}([-xe^{-x}]_{0}^{b} + \int_{0}^{b}e^{-x}\,dx) = \lim_{b\to\infty}(-be^{-b} + 1 - e^{-b}) = 1$, where $\lim_{b\to\infty}be^{-b} = 0$ holds because $e^{b} \ge b^{2}/2$ for $b > 0$ (Definition A.10) implies $0 < be^{-b} \le 2/b \to 0$.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 585-597; manuscript p. 37-38.

---

### Example (2.13 hourly wage expectation)

**Depends on:** Definition 2.11, Example (2.10 hourly wage density)

**Statement.**
**Example**: Hourly Wage Distribution (Figure 2.5). The expected value is \$23.92. Examine the density plot in Figure 2.7. The expected value is approximately in the middle of the grey shaded region. This is the center of mass, balancing the high mode to the left and the thick tail to the right.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 599-599; manuscript p. 38.

---

### Example (2.13 uniform second moment)

**Depends on:** Definition 2.12

**Statement.**
**Example**: $X \sim f(x)=1$ on $0 \leq x \leq 1$. Then $\mathbb{E}\left[X^{2}\right]=\int_{0}^{1} x^{2} d x=1 / 3$.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 609-609; manuscript p. 38.

---

### Example (2.13 expected log wage)

**Depends on:** Definition 2.12, Example (2.11 log wage density)

**Statement.**
**Example**: Log Wage Distribution (Figure 2.8). The expected value is $\mathbb{E}[\log (\mathrm{wage})]=2.95$. Examine the density plot in Figure 2.8. The expected value is the approximate mid-point of the density since it is approximately symmetric.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 611-611; manuscript p. 38.

---

### Example (2.13 scaled exponential expectation)

**Depends on:** Theorem 2.5, Example (2.13 exponential expectation), Example (2.11 scaled exponential density)

**Statement.**
**Example**: $f(x)=\exp (-x)$ on $x \geq 0$. Make the transformation $Y=\lambda X$. By the linearity of expectations and our previous calculation $\mathbb{E}[X]=1$

$$
    \mathbb{E}[Y]=\mathbb{E}[\lambda X]=\lambda \mathbb{E}[X]=\lambda .
$$

Alternatively, by transformation of variables we have previous shown that $Y$ has density $\exp (-y / \lambda) / \lambda$. By direct calculation we can show that that

$$
    \mathbb{E}[Y]=\int_{0}^{\infty} y \exp \left(-\frac{y}{\lambda}\right) \frac{1}{\lambda} d y=\lambda.
$$

Either calculation shows that the expected value of $Y$ is $\lambda$.

**Note (addendum).** Mathematical completion: The second calculation (via the transformed density $\exp(-y/\lambda)/\lambda$ on $y \ge 0$ from `Example (2.11 scaled exponential density)`) implicitly requires $\lambda > 0$, whereas the first calculation ($\mathbb{E}[\lambda X] = \lambda\mathbb{E}[X] = \lambda$ by Theorem 2.5) holds for every $\lambda \in \mathbb{R}$.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 633-645; manuscript p. 38.

---

### Example (2.14 infinite Pareto expectation)

**Depends on:** Definition 2.11

**Statement.**
**Example**: $f(x)=x^{-2}$ for $x>1$. This is a valid density since $\int_{1}^{\infty} f(x) d x=\int_{1}^{\infty} x^{-2} d x=-\left.x^{-1}\right\vert_{1} ^{\infty}=1$. However the expectation is

$$
    \mathbb{E}[X]=\int_{1}^{\infty} x f(x) d x=\int_{1}^{\infty} x^{-1} d x=\left.\log (x)\right\vert_{1} ^{\infty}=\infty .
$$

Thus the expectation is infinite. The reason is because the integral $\int_{1}^{\infty} x^{-1} d x$ is not convergent. The density $f(x)=x^{-2}$ is a special case of the Pareto distribution, which is used to model heavy-tailed distributions.

**Note (addendum).** Mathematical completion: Implicitly $f(x) = 0$ for $x \le 1$ (`Definition (3.21 Pareto distribution)` with $\alpha = 1$). Because $X > 1 > 0$ $\mathbb{P}$-almost surely, its negative-half integral vanishes ($I_{2} = 0$ in Definition 2.23) while $I_{1} = +\infty$, so $\mathbb{E}[X] = +\infty$ exists as an extended real value (`MeasureTheory.lintegral`), in contrast to the Cauchy distribution where $I_{1} = +\infty$ and $I_{2} = -\infty$.

**Note.** Section 2.14 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 651-657; manuscript p. 39.

---

### Example (2.14 undefined Cauchy expectation)

**Depends on:** Definition 2.11

**Statement.**
**Example**: $f(x)=\frac{1}{\pi\left(1+x^{2}\right)}$ for $x \in \mathbb{R}$. The expected value is

$$
    \begin{aligned}
    \mathbb{E}[X] & =\int_{-\infty}^{\infty} x f(x) d x \cr
    & =\int_{0}^{\infty} \frac{x}{\pi\left(1+x^{2}\right)} d x+\int_{-\infty}^{0} \frac{x}{\pi\left(1+x^{2}\right)} d x \cr
    & =\left.\frac{\log \left(1+x^{2}\right)}{2 \pi}\right\vert_{0} ^{\infty}-\left.\frac{\log \left(1+x^{2}\right)}{2 \pi}\right\vert_{0} ^{\infty} \cr
    & =\log (\infty)-\log (\infty)
    \end{aligned}
$$

which is undefined. This is called the Cauchy distribution.

**Note (addendum).** Mathematical completion: Note first that $f(x) = \frac{1}{\pi(1 + x^{2})}$ is a valid PDF by Theorem 2.3 (`Definition (3.13 Cauchy distribution)` and Davidson (1994, Example 8.11)) since $f(x) > 0$ and $\int_{-\infty}^{\infty}\frac{dx}{\pi(1 + x^{2})} = \frac{1}{\pi}[\arctan x]_{-\infty}^{\infty} = \frac{1}{\pi}(\frac{\pi}{2} - (-\frac{\pi}{2})) = 1$. Although the symmetric Cauchy principal value $\lim_{T\to\infty}\int_{-T}^{T}\frac{x}{\pi(1+x^{2})}\,dx = 0$ exists because the integrand is odd, Lebesgue and improper Riemann integrability (Definition 2.11, Definition 2.23, Davidson (1994, Example 9.5), and `hansen_2022_econometrics :: Definition (2.2 expectation)`) require the positive and negative tails to converge *independently* ($I_{1} = \int_{0}^{\infty}\frac{x}{\pi(1+x^{2})}\,dx < \infty$ and $-I_{2} = \int_{-\infty}^{0}\frac{\vert x\vert}{\pi(1+x^{2})}\,dx < \infty$), which fails here since $\mathbb{E}\vert X\vert = \infty$ (and indeed the sample mean of i.i.d. standard Cauchy draws remains standard Cauchy rather than concentrating at ${0}$).

**Note.** Section 2.14 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 659-670; manuscript p. 39.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (2.16 Bernoulli mean and variance)

**Depends on:** Definition 2.14, Definition 2.15, Exercise 2.4

**Statement.**
**Example**: A Bernoulli random variable takes the value 1 with probability $p$ and 0 with probability ${1}-p$.

$$
    X=\left\{\begin{array}{llc}
    1 & \text { with probability } & p \cr
    0 & \text { with probability } & 1-p .
    \end{array}\right.
$$

This has mean and variance

$$
    \begin{aligned}
    \mu & =p \cr
    \sigma^{2} & =p(1-p) .
    \end{aligned}
$$

See Exercise 2.4.

**Note (addendum).** Mathematical completion: Requires $p \in [0, 1]$ so that $X$ has a valid probability mass function (under which $\sigma^{2} = p(1 - p) \in [0, 1/4]$, vanishing iff $p \in \{0, 1\}$; see `Result (3.2 Bernoulli moments)`).

**Note.** The text refers to Exercise 2.4 for the calculation. The exercise is posed without a solution. Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 761-779; manuscript p. 41.

---

### Example (2.16 exponential mean and variance)

**Depends on:** Definition 2.14, Definition 2.15, Exercise 2.5

**Statement.**
**Example**: An exponential random variable has density

$$
    f(x)=\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right)
$$

for $x \geq 0$. This has mean and variance

$$
    \begin{aligned}
    \mu & =\lambda \cr
    \sigma^{2} & =\lambda^{2} .
    \end{aligned}
$$

See Exercise 2.5.

**Note (addendum).** Mathematical completion: Requires scale parameter $\lambda > 0$ (and $f(x) = 0$ for $x < 0$) so that $f$ is a valid probability density on $\mathbb{R}$ (`Result (3.9 exponential moments)`).

**Note.** The text refers to Exercise 2.5 for the calculation. The exercise is posed without a solution. Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 781-796; manuscript p. 41.

---

### Example (2.16 hourly wages)

**Depends on:** Definition 2.14, Definition 2.15, Definition 2.17

**Statement.**
**Example**: Hourly Wages. (Figure 2.5). The mean, variance, and standard deviation are

$$
    \begin{aligned}
    \mu & =24 \cr
    \sigma^{2} & =429 \cr
    \sigma & =20.7 .
    \end{aligned}
$$

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 798-806; manuscript p. 41.

---

### Example (2.16 years of education)

**Depends on:** Definition 2.14, Definition 2.15, Definition 2.17

**Statement.**
**Example**: Years of Education. (Figure 2.2(c)). The mean, variance, and standard deviation are

$$
    \begin{aligned}
    \mu & =13.9 \cr
    \sigma^{2} & =7.5 \cr
    \sigma & =2.7 .
    \end{aligned}
$$

**Note (printed slip).** The example cites Figure 2.2(c). Figure 2.2 has only panels (a) and (b); the education distribution is Figure 2.2(b).

**Note (addendum).** Mathematical completion: Note that the ten-point rounded approximation displayed earlier in `Example (2.5 years of education)` has exact mean ${13.979}$, variance ${6.6546}$, and standard deviation ${2.580}$, whereas the reported $\mu = 13.9$, $\sigma^{2} = 7.5$, and $\sigma = \sqrt{7.5} \approx 2.7386 \simeq 2.7$ are computed from the full underlying CPS schooling distribution (which includes small positive probability masses below ${8}$ years of schooling visible in Figure 2.2(b)).

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 808-816; manuscript p. 41.

---

### Example (2.18 convexity and concavity)

**Depends on:** Definition 2.20

**Statement.**
Examples of convex functions are the exponential $g(x)=\exp (x)$ and quadratic $g(x)=x^{2}$. Examples of concave functions are the logarithm $g(x)=\log (x)$ and square root $g(x)=x^{1 / 2}$ for $x \geq 0$.

Concavity is illustrated in Figure 2.9. A concave function $f(x)$ is displayed, and a chord between the points $a$ and $b$ is drawn. The chord lies below the function. The point $c$ lies on the chord, and is less than the point $d$ which lies on the function.

*[Figure 2.9: image not reproduced; see manuscript p. 43.]*
Figure 2.9: Concavity

**Note (addendum).** Mathematical completion: For $g(x) = \log(x)$ the domain must be the strictly positive open half-line $x > 0$ (since ${\log 0}$ is undefined, whereas $x^{1/2}$ is defined and concave on $x \ge 0$). Strict convexity and concavity follow from the second-derivative criterion on open intervals: $(\exp x)'' = \exp x > 0$ and $(x^{2})'' = 2 > 0$ on $\mathbb{R}$, while $(\log x)'' = -x^{-2} < 0$ and $(x^{1/2})'' = -\frac{1}{4}x^{-3/2} < 0$ on $(0, \infty)$ (extending to $x = 0$ for $x^{1/2}$ by continuity).

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 848-850, 881-882; manuscript p. 42-43.

---

### Example (2.18 four Jensen bounds)

**Depends on:** Theorem 2.9

**Statement.**
Examples of Jensen's inequality are:

1. $\exp (\mathbb{E}[X]) \leq \mathbb{E}[\exp (X)]$
2. $(\mathbb{E}[X])^{2} \leq \mathbb{E}\left[X^{2}\right]$
3. $\mathbb{E}[\log (X)] \leq \log (\mathbb{E}[X])$
4. $\mathbb{E}\left[X^{1 / 2}\right] \leq(\mathbb{E}[X])^{1 / 2}$.

**Note (addendum).** Mathematical completion: All four inequalities require $\mathbb{E}\vert X\vert < \infty$ so $\mathbb{E}[X] \in \mathbb{R}$ is finite (for finite real-valued expectations in Mathlib, assume $\mathbb{E}[\exp(X)] < \infty$ in 1, $\mathbb{E}[X^{2}] < \infty$ in 2, and $\mathbb{E}\vert\log(X)\vert < \infty$ in 3, though under Definition 2.23 bounds 1–2 hold in $(-\infty, \infty]$ and bound 3 holds in $[-\infty, \infty)$ without extra upper/lower integrability since $\log x \le x - 1$). In addition, bound 3 requires $\mathbb{P}[X > 0] = 1$ (giving $\mathbb{E}[X] > 0$, equivalent upon exponentiating to the geometric-arithmetic mean bound $\exp(\mathbb{E}[\log X]) \le \mathbb{E}[X]$ in `hansen_2022_econometrics :: Result (2.4 geometric mean comparison)`) and bound 4 requires $\mathbb{P}[X \ge 0] = 1$ (under which $\mathbb{E}[X] < \infty$ automatically implies $\mathbb{E}[X^{1/2}] \le 1 + \mathbb{E}[X] < \infty$). Because all four functions are strictly convex or strictly concave on their domains, equality holds in each (when finite) iff $X$ is degenerate (Theorem 2.9).

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 874-874, 876-879; manuscript p. 42-43.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (2.20 standard normal symmetry)

**Depends on:** Definition (2.20 symmetric distribution)

**Statement.**
For example, the standard normal density $\phi(x)=(2 \pi)^{-1 / 2} \exp \left(-x^{2} / 2\right)$ is symmetric about zero.

**Note.** Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 1000-1000; manuscript p. 45.

---

### Example (2.21 minimum bid auction)

**Depends on:** none

**Statement.**
Sometimes we only observe part of a distribution. For example, consider a sealed bid auction for a work of art with a minimum bid requirement. Assuming that participants make a bid based on their personal valuation, they will only make bids if their personal valuation is at least as high as the required minimum. Thus we do not observe "bids" from these participants. This is an example of truncation from below. Truncation is a specific transformation of a random variable.

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1041-1041; manuscript p. 46.

---

### Example (2.21 graphical density truncation)

**Depends on:** Definition (2.21 truncated distribution)

**Statement.**
*[Figure 2.10: image not reproduced; see manuscript p. 47.]*
Figure 2.10: Truncation

Trucation from below is illustrated in Figure 2.10. The untruncated density function is marked as $f(x)$. The truncated density is marked as $f^{*}(x)$. The portion of $f(x)$ below 2 is eliminated and the density above 2 is shifted up to compensate.

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1087-1090; manuscript p. 47.

---

### Example (2.21 truncated exponential distribution)

**Depends on:** Definition (2.21 truncated distribution)

**Statement.**
An interesting example is the exponential $F(x)=1-e^{-x / \lambda}$ with density $f(x)=\lambda^{-1} e^{-x / \lambda}$ and mean $\lambda$. The truncated density is

$$
    f(x \mid X \geq c)=\frac{\lambda^{-1} e^{-x / \lambda}}{e^{-c / \lambda}}=\lambda^{-1} e^{-(x-c) / \lambda} .
$$

This is also the expontial distribution, but shifted by $c$. The mean of this distribution is $c+\lambda$, which is the same as the original exponential distribution shifted by $c$. This is a "memoryless" property of the exponential distribution.

**Note (addendum).** Mathematical completion: Requires $\lambda > 0$ and truncation threshold $c \ge 0$ (for $c < 0$, $F(c) = 0$ so $1 - F(c) = 1 \ne e^{-c/\lambda}$ and truncation at $X \ge c$ leaves the original density on $[0, \infty)$ unchanged), with the truncated density supported on $x \ge c$ ($f(x \mid X \ge c) = \lambda^{-1}e^{-(x-c)/\lambda}\mathbb{1}_{[c, \infty)}(x)$). Substituting $u = x - c \ge 0$ verifies the stated conditional mean: $\mathbb{E}[X \mid X \ge c] = \int_{c}^{\infty}x\lambda^{-1}e^{-(x-c)/\lambda}\,dx = \int_{0}^{\infty}(c + u)\lambda^{-1}e^{-u/\lambda}\,du = c\int_{0}^{\infty}\lambda^{-1}e^{-u/\lambda}\,du + \int_{0}^{\infty}u\lambda^{-1}e^{-u/\lambda}\,du = c + \lambda$.

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1092-1098; manuscript p. 47.

---

### Example (2.22 purchases and top-coding)

**Depends on:** Definition (2.22 censored random variable)

**Statement.**
Censoring is common in economic applications. A standard example is consumer purchases of individual items. In this case one constraint is $X^{*} \geq 0$ and consequently we typically observe a discrete mass at zero. Another standard example is "top-coding" where a continuous variable such as income is recorded either in categories or is continuous up to a top category "income above \$Y". All incomes above this threshold are recorded at the threshold \$Y.

**Note.** Section 2.22 Censored Distributions. Source passage: Ch_02/Ch_02.md, lines 1124-1124; manuscript p. 48.

---

### Example (2.23 uniform MGF)

**Depends on:** Definition 2.21, Definition 2.12

**Statement.**
**Example**: $U[0,1]$. The density is $f(x)=1$ for $0 \leq x \leq 1$. The MGF is

$$
    M(t)=\int_{-\infty}^{\infty} \exp (t x) f(x) d x=\int_{0}^{1} \exp (t x) d x=\frac{\exp (t)-1}{t}.
$$

**Note (addendum).** Mathematical completion: Because $\frac{\exp(t) - 1}{t}$ divides by zero at $t = 0$, the displayed quotient holds for $t \ne 0$, supplemented at $t = 0$ by $M(0) = \int_{0}^{1}1\,dx = 1$, which together form the entire real-analytic function $M(t) = \sum_{k=0}^{\infty}\frac{t^{k}}{(k + 1)!}$ for all $t \in \mathbb{R}$ (`Result (3.8 uniform moments)`).

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1143-1147; manuscript p. 48.

---

### Example (2.23 exponential MGF)

**Depends on:** Definition 2.21, Definition 2.12

**Statement.**
**Example**: Exponential Distribution. The density is $f(x)=\lambda^{-1} \exp (x / \lambda)$ for $x \geq 0$. The MGF is

$$
    M(t)=\int_{-\infty}^{\infty} \exp (t x) f(x) d x=\frac{1}{\lambda} \int_{0}^{\infty} \exp (t x) \exp \left(-\frac{x}{\lambda}\right) d x=\frac{1}{\lambda} \int_{0}^{\infty} \exp \left(\left(t-\frac{1}{\lambda}\right) x\right) d x.
$$

This integral is only convergent if $t<1 / \lambda$. Assuming this holds make the change of variables $y=\left(t-\frac{1}{\lambda}\right) x$ and we find the above integral equals

$$
    M(t)=-\frac{1}{\lambda\left(t-\frac{1}{\lambda}\right)}=\frac{1}{1-\lambda t} .
$$

In this example the MGF is finite only on the region $t<1 / \lambda$.

**Note (printed slip).** The density is printed as f(x) = λ^(−1) exp(x/λ). Read λ^(−1) exp(−x/λ), the exponential density that the integral on the next line uses.

**Note (addendum).** Mathematical completion: Assumes scale parameter $\lambda > 0$. In the change of variables $y = (t - 1/\lambda)x$ for $t < 1/\lambda$, note that $t - 1/\lambda < 0$ reverses orientation, mapping $x \in [0, \infty)$ onto $y \in (-\infty, 0]$ with $dx = (t - 1/\lambda)^{-1}\,dy$, so $\frac{1}{\lambda}\int_{0}^{\infty}e^{(t - 1/\lambda)x}\,dx = \frac{1}{\lambda(t - 1/\lambda)}\int_{0}^{-\infty}e^{y}\,dy = \frac{1}{\lambda(1/\lambda - t)}\int_{-\infty}^{0}e^{y}\,dy = \frac{1}{1 - \lambda t}$; at the boundary $t = 1/\lambda$ (and for $t > 1/\lambda$), $\exp((t - 1/\lambda)x) \ge 1$ on $[0, \infty)$ gives $M(t) = +\infty$, so $\mathcal{D}_{M} = (-\infty, 1/\lambda)$ (which contains the open neighborhood $(-1/\lambda, 1/\lambda)$ of ${0}$).

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1149-1161; manuscript p. 48.

---

### Example (2.23 divergent MGF)

**Depends on:** Definition 2.21, Definition 2.12

**Statement.**
**Example**: $f(x)=x^{-2}$ for $x>1$. The MGF is

$$
    M(t)=\int_{1}^{\infty} \exp (t x) x^{-2} d x=\infty
$$

for $t>0$. This non-convergence means that in this example the MGF cannot be succesfully used for calculations.

**Note (addendum).** Mathematical completion: Implicitly $f(x) = 0$ for $x \le 1$. To prove $M(t) = \infty$ for every $t > 0$, note from the Maclaurin series $e^{tx} = \sum_{k=0}^{\infty}\frac{(tx)^{k}}{k!} \ge \frac{t^{2}x^{2}}{2}$ for $x > 0$ (Definition A.10) that $e^{tx}x^{-2} \ge t^{2}/2 > 0$ on $[1, \infty)$, whence $\int_{1}^{\infty}e^{tx}x^{-2}\,dx \ge \int_{1}^{\infty}\frac{t^{2}}{2}\,dx = \infty$. By contrast, for all $t \le 0$ and $x > 1$, $0 < e^{tx} \le 1$ implies $M(t) \le \int_{1}^{\infty}x^{-2}\,dx = 1 < \infty$, so the effective domain is $\mathcal{D}_{M} = (-\infty, 0]$; because ${0}$ is a boundary point rather than an interior point of $\mathcal{D}_{M}$, Theorem 2.17 does not apply.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1163-1169; manuscript p. 48-49.

---

### Example (2.23 uniform first moment)

**Depends on:** Example (2.23 uniform MGF), Theorem 2.17, Theorem A.12

**Statement.**
**Example**: $U[0,1]$. The MGF is $M(t)=t^{-1}(\exp (t)-1)$. Using L'Hôpital's rule (Theorem A.12)

$$
    M(0)=\exp (0)=1 .
$$

Using the derivative rule of differentiation and L'Hôpital's rule

$$
    \mathbb{E}[X]=\left.\frac{d}{d t} \frac{\exp (t)-1}{t}\right\vert_{t=0}=\left.\frac{t \exp (t)-(\exp (t)-1)}{t^{2}}\right\vert_{t=0}=\frac{\exp (0)}{2}=\frac{1}{2} .
$$

**Note (addendum).** Mathematical completion: Two calculus details underlie the displayed calculation: (1) Because $M(t) = (e^{t} - 1)/t$ holds for $t \ne 0$ with $M(0) = 1$, differentiating the quotient (Theorem A.10) gives $M'(t) = (t e^{t} - e^{t} + 1)/t^{2}$ for $t \ne 0$; applying L'Hôpital's rule (Theorem A.12) to this ${0}/0$ ratio as $t \to 0$ differentiates numerator $(e^{t} + t e^{t} - e^{t} = t e^{t})$ and denominator $(2t)$ to give $\lim_{t\to 0}\frac{te^{t}}{2t} = \lim_{t\to 0}\frac{e^{t}}{2} = \frac{1}{2}$, which equals $M'(0)$ because $M$ is continuous at ${0}$ and $\lim_{t\to 0}M'(t)$ exists (by Theorem A.14). (2) Even more directly, from the global power series $M(t) = \sum_{k=0}^{\infty}\frac{t^{k}}{(k+1)!} = 1 + \frac{t}{2} + \frac{t^{2}}{6} + \cdots$, reading off $M^{(m)}(0) = \frac{1}{m + 1}$ immediately gives $\mathbb{E}[X^{m}] = \frac{1}{m + 1}$ for all $m \ge 1$.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1193-1203; manuscript p. 49.

---

### Example (2.23 exponential first two moments)

**Depends on:** Example (2.23 exponential MGF), Theorem 2.17

**Statement.**
**Example**: Exponential Distribution. The MGF is $M(t)=(1-\lambda t)^{-1}$. The first moment is

$$
    \mathbb{E}[X]=\left.\frac{d}{d t} \frac{1}{1-\lambda t}\right\vert_{t=0}=\left.\frac{\lambda}{(1-\lambda t)^{2}}\right\vert_{t=0}=\lambda .
$$

The second moment is

$$
    \mathbb{E}\left[X^{2}\right]=\left.\frac{d^{2}}{d t^{2}} \frac{1}{1-\lambda t}\right\vert_{t=0}=\left.\frac{2 \lambda^{2}}{(1-\lambda t)^{3}}\right\vert_{t=0}=2 \lambda^{2} .
$$

**Note (addendum).** Mathematical completion: Assumes $\lambda > 0$, so $M(t) = (1 - \lambda t)^{-1}$ is finite on $(-\infty, 1/\lambda)$ containing the open neighborhood $(-1/\lambda, 1/\lambda)$ of ${0}$ required by Theorem 2.17; more generally, $M^{(m)}(t) = m!\lambda^{m}(1 - \lambda t)^{-(m+1)}$ gives $\mathbb{E}[X^{m}] = M^{(m)}(0) = m!\lambda^{m}$ for all integers $m \ge 1$, and Theorem 2.6 recovers $\operatorname{var}[X] = 2\lambda^{2} - \lambda^{2} = \lambda^{2}$.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1205-1215; manuscript p. 49.

---

### Example (2.24 exponential cumulants)

**Depends on:** Definition (2.24 cumulants), Example (2.23 exponential MGF)

**Statement.**
**Example**: Exponential Distribution. The MGF is $M(t)=(1-\lambda t)^{-1}$. The cumulant generating function is $K(t)=-\log (1-\lambda t)$. The first four derivatives are

$$
    \begin{aligned}
    & K^{(1)}(t)=\frac{\lambda}{1-\lambda t} \cr
    & K^{(2)}(t)=\frac{\lambda^{2}}{(1-\lambda t)^{2}} \cr
    & K^{(3)}(t)=\frac{2 \lambda^{3}}{(1-\lambda t)^{3}} \cr
    & K^{(4)}(t)=\frac{6 \lambda^{4}}{(1-\lambda t)^{4}} .
    \end{aligned}
$$

Thus the first four cumulants of the distribution are $\lambda, \lambda^{2}, 2 \lambda^{3}$ and $6 \lambda^{4}$.

**Note (addendum).** Mathematical completion: Assumes $\lambda > 0$ (so $K(t) = -\log(1 - \lambda t)$ is smooth on $(-\infty, 1/\lambda)$). More generally, expanding $-\log(1 - \lambda t) = \sum_{r=1}^{\infty}\frac{(\lambda t)^{r}}{r} = \sum_{r=1}^{\infty}(r - 1)!\,\lambda^{r}\frac{t^{r}}{r!}$ for $\vert t\vert < 1/\lambda$ gives all cumulants $\kappa_{r} = (r - 1)!\,\lambda^{r}$ for $r \ge 1$ ($r = 1, 2, 3, 4$ giving $\lambda, \lambda^{2}, 2\lambda^{3}, 6\lambda^{4}$).

**Note.** Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1319-1330; manuscript p. 51.

---

### Example (2.25 exponential characteristic function)

**Depends on:** Definition 2.22, Definition 2.12

**Statement.**
**Example**: Exponential Distribution. The density is $f(x)=\lambda^{-1} \exp (-x / \lambda)$ for $x \geq 0$. The CF is

$$
    C(t)=\int_{0}^{\infty} \exp (i t x) \frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right) d x=\frac{1}{\lambda} \int_{0}^{\infty} \exp \left(\left(i t-\frac{1}{\lambda}\right) x\right) d x.
$$

Making the change of variables $y=\left(i t-\frac{1}{\lambda}\right) x$ we find the above integral equals

$$
    M(t)=-\frac{1}{\lambda\left(i t-\frac{1}{\lambda}\right)}=\frac{1}{1-\lambda i t} .
$$

This is finite for all $t$.

**Note (printed slip).** The final display is labelled M(t). It is the characteristic function: read C(t) = 1/(1 − λit).

**Note (addendum).** Mathematical completion: Assumes $\lambda > 0$. Note that for $t \ne 0$, $y = (it - 1/\lambda)x$ maps $[0, \infty)$ onto a ray in the complex plane $\mathbb{C}$ rather than a real interval, so treating it as an ordinary real substitution skips complex-integration justification. To prove $C(t) = (1 - i\lambda t)^{-1}$ rigorously by real calculus alone, apply Theorem A.20 separately to the real and imaginary parts of the complex antiderivative $G(x) := (it - 1/\lambda)^{-1}\exp((it - 1/\lambda)x)$ on $[0, B]$ ($it - 1/\lambda \ne 0$ since $\lambda > 0$ and $t \in \mathbb{R}$, with $G'(x) = (\cos(tx) + i\sin(tx))e^{-x/\lambda}$): $\frac{1}{\lambda}\int_{0}^{B}e^{(it - 1/\lambda)x}\,dx = \frac{1}{\lambda(it - 1/\lambda)}[e^{(it - 1/\lambda)B} - 1]$. Since $\vert e^{(it - 1/\lambda)B}\vert = \vert e^{itB}\vert e^{-B/\lambda} = e^{-B/\lambda} \to 0$ as $B \to \infty$, letting $B \to \infty$ gives $C(t) = -\frac{1}{\lambda(it - 1/\lambda)} = \frac{1}{1 - i\lambda t} = \frac{1 + i\lambda t}{1 + \lambda^{2}t^{2}}$ for all $t \in \mathbb{R}$.

**Note.** Section 2.25 Characteristic Function. Source passage: Ch_02/Ch_02.md, lines 1346-1358; manuscript p. 51.
