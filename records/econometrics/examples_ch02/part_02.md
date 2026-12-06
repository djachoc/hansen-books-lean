[Econometrics: records](../README.md) / [`examples_ch02`](../examples_ch02.md) / part 2 of 2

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

---

### Example (2.24 education and ability)

**Depends on:** Result (2.24 omitted variable bias)

**Statement.**
For example, suppose $Y$ is log wages, $X _ {1}$ is education, and $X _ {2}$ is intellectual ability. It seems reasonable to suppose that education and intellectual ability are positively correlated (highly able individuals attain higher levels of education) which means $\Gamma _ {12}\gt0$. It also seems reasonable to suppose that conditional on education, individuals with higher intelligence will earn higher wages on average, so that $\beta _ {2}\gt0$. This implies that $\Gamma _ {12} \beta _ {2}\gt0$ and $\gamma _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2}\gt\beta _ {1}$. Therefore, it seems reasonable to expect that in a regression of wages on education with intelligence omitted (as the latter is not measured), the coefficient on education is higher than in a regression where intelligence is included. In other words, in this context the omitted variable biases the regression coefficient upwards. It is possible, for example, that $\beta _ {1}=0$ so that education has no direct effect on wages yet $\gamma _ {1}=\Gamma _ {12} \beta _ {2}\gt0$ meaning that the regression coefficient on education alone is positive, but is a consequence of the unmodeled correlation between education and intellectual ability.

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1451-1451; manuscript p. 43.

---

### Example (2.24 three nested projections)

**Depends on:** Result (2.22 regression coefficient sub-vectors), Result (2.24 omitted variable bias)

**Statement.**
Unfortunately, the above simple characterization of omitted variable bias does not immediately carry over to more complicated settings, as discovered by Luca, Magnus, and Peracchi (2018). For example, suppose we compare three nested projections

$$
    \begin{aligned}
    & Y=X _ {1}^{\prime} \gamma _ {1}+u _ {1} \cr
    & Y=X _ {1}^{\prime} \delta _ {1}+X _ {2}^{\prime} \delta _ {2}+u _ {2} \cr
    & Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+X _ {3}^{\prime} \beta _ {3}+e .
    \end{aligned}
$$

We can call them short, medium, and long regressions. Suppose that the parameter of interest is $\beta _ {1}$ in the long regression. We are interested in the consequences of omitting $X _ {3}$ when estimating the medium regression, and of omitting both $X _ {2}$ and $X _ {3}$ when estimating the short regression. In particular we are interested in the question: Is it better to estimate the short or medium regression, given that both omit $X _ {3}$ ? Intuition suggests that the medium regression should be "less biased" but it is worth investigating in greater detail. By similar calculations to those above, we find that

$$
    \begin{aligned}
    & \gamma _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2}+\Gamma _ {13} \beta _ {3} \cr
    & \delta _ {1}=\beta _ {1}+\Gamma _ {13 \cdot 2} \beta _ {3}
    \end{aligned}
$$

where $\Gamma _ {13 \cdot 2}=𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {13 \cdot 2}$ using the notation from Section 2.22.

We see that the bias in the short regression coefficient is $\Gamma _ {12} \beta _ {2}+\Gamma _ {13} \beta _ {3}$ which depends on both $\beta _ {2}$ and $\beta _ {3}$, while that for the medium regression coefficient is $\Gamma _ {13 \cdot 2} \beta _ {3}$ which only depends on $\beta _ {3}$. So the bias for the medium regression is less complicated and intuitively seems more likely to be smaller than that of the short regression. However it is impossible to strictly rank the two. It is quite possible that $\gamma _ {1}$ is less biased than $\delta _ {1}$. Thus as a general rule it is unknown if estimation of the medium regression will be less biased than estimation of the short regression.

**Note (addendum).** Mathematical completion (omitted derivations of short/medium bias formulas and explicit collider counterexample): Assume `Assumption 2.1` holds for $(X _ {1}^{\prime}, X _ {2}^{\prime}, X _ {3}^{\prime})^{\prime}$. (1) *Derivations*: Projecting $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + X _ {3}^{\prime}\beta _ {3} + e$ ($𝔼[X _ {j}e] = 0$, $j = 1, 2, 3$) onto $X _ {1}$ directly gives $\gamma _ {1} = 𝑸 _ {11}^{-1}𝔼[X _ {1}(X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + X _ {3}^{\prime}\beta _ {3} + e)] = \beta _ {1} + \Gamma _ {12}\beta _ {2} + \Gamma _ {13}\beta _ {3}$ where $\Gamma _ {1j} := 𝑸 _ {11}^{-1}𝑸 _ {1j}$. For the medium projection onto $(X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime}$, let $U _ {1} := X _ {1} - 𝑸 _ {12}𝑸 _ {22}^{-1}X _ {2}$ be the projection residual of $X _ {1}$ on $X _ {2}$, which satisfies $𝔼[U _ {1}X _ {2}^{\prime}] = 𝟎$, $𝔼[U _ {1}U _ {1}^{\prime}] = 𝑸 _ {11 \cdot 2} \gt 0$, $𝔼[U _ {1}e] = 0$, and $𝔼[U _ {1}X _ {3}^{\prime}] = 𝑸 _ {13} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {23} =: 𝑸 _ {13 \cdot 2}$; by the multivariate FWL formula (`Result (2.23 coefficient decomposition)`), $\delta _ {1} = 𝑸 _ {11 \cdot 2}^{-1}𝔼[U _ {1}Y] = 𝑸 _ {11 \cdot 2}^{-1}𝔼[U _ {1}(X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + X _ {3}^{\prime}\beta _ {3} + e)] = \beta _ {1} + 𝑸 _ {11 \cdot 2}^{-1}𝑸 _ {13 \cdot 2}\beta _ {3} = \beta _ {1} + \Gamma _ {13 \cdot 2}\beta _ {3}$. (2) *Explicit witness where the medium regression is strictly more biased than the short regression* (cf. Luca, Magnus, and Peracchi (2018)): Let $Z _ {1}, Z _ {2}, Z _ {3} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, set scalar $X _ {1} = Z _ {1} + Z _ {2}$, collider $X _ {2} = Z _ {1} + Z _ {3}$, omitted variable $X _ {3} = Z _ {3}$, and $Y = X _ {1}\beta _ {1} + X _ {3}$ ($\beta _ {2} = 0$, $\beta _ {3} = 1$, $e = 0$). Since $𝔼[X _ {1}X _ {3}] = 0$ ($\Gamma _ {13} = 0$) and $\beta _ {2} = 0$, the short regression has *zero* bias ($\gamma _ {1} = \beta _ {1}$), whereas $Q _ {11} = Q _ {22} = 2$ and $Q _ {12} = Q _ {23} = 1$ give $Q _ {11 \cdot 2} = 3/2$, $Q _ {13 \cdot 2} = 0 - 1 \cdot (1/2) \cdot 1 = -1/2$, and $\Gamma _ {13 \cdot 2} = -1/3$, so controlling for $X _ {2}$ induces nonzero collider bias $\delta _ {1} - \beta _ {1} = -1/3 \ne 0$.

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1453-1474; manuscript p. 43-44.

**Note (references).** (1) De Luca, Giuseppe, Jan R. Magnus, and Franco Peracchi (2018): “Balanced variable addition in linear models” *Journal of Economic Surveys*, 32, 1183-1200. · [DOI 10.1111/joes.12245](https://doi.org/10.1111/joes.12245)

---

### Example (2.26 grouped family heights)

**Depends on:** Definition (2.26 regression fallacy)

**Statement.**
The regression fallacy arises in related empirical situations. Suppose you sort families into groups by the heights of the parents, and then plot the average heights of each subsequent generation over time. If the population is stable, the regression property implies that the plots lines will converge – children's height will be more average than their parents. The regression fallacy is to incorrectly conclude that the population is converging. A message to be learned from this example is that such plots are misleading for inferences about convergence.

**Note (addendum).** Mathematical completion: Formally, if a stationary across-generation Markov process $\lbrace X _ {t}\rbrace _ {t \ge 0}$ satisfies $𝔼[X _ {t}] \equiv \mu$, $\mathop{\mathrm{var}}\nolimits[X _ {t}] \equiv \sigma^{2} \in (0, \infty)$, and linear CEF $𝔼[X _ {t+1} \mid X _ {t}, \ldots, X _ {0}] = (1 - \rho)\mu + \rho X _ {t}$ with ${\vert\rho\vert \lt 1}$, then for any initial parent-height group $A \in ℬ(ℝ)$ with $ℙ[X _ {0} \in A] \gt 0$, iterating `Theorem 2.2` gives $𝔼[X _ {m} \mid X _ {0} \in A] - \mu = \rho^{m}(𝔼[X _ {0} \mid X _ {0} \in A] - \mu) \to 0$ exponentially as $m \to \infty$, even though unconditional cross-sectional dispersion $\mathop{\mathrm{var}}\nolimits[X _ {m}] \equiv \sigma^{2}$ is completely constant across all $m \ge 0$.

**Note.** Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1563-1563; manuscript p. 45.

---

### Example (2.26 department store profits)

**Depends on:** Definition (2.26 regression fallacy)

**Statement.**
The regression fallacy is subtle. It is easy for intelligent economists to succumb to its temptation. A famous example is *The Triumph of Mediocrity in Business* by Horace Secrist published in 1933. In this book, Secrist carefully and with great detail documented that in a sample of department stores over 1920-1930, when he divided the stores into groups based on 1920-1921 profits, and plotted the average profits of these groups for the subsequent 10 years, he found clear and persuasive evidence for convergence "toward mediocrity". Of course, there was no discovery – regression to the mean is a necessary feature of stable distributions.

**Note.** Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1565-1565; manuscript p. 46.

---

### Example (2.28 quadratic conditional mean)

**Depends on:** Definition 2.5, Definition (2.5 conditional expectation function)

**Statement.**
To see these points in a simple example, suppose that the true process is $Y=X+X^{2}$ with $X \sim \mathrm{\nobreakspace N}(0,1)$. In this case the true CEF is $m(x)=x+x^{2}$ and there is no error. Now consider the linear projection of $Y$ on $X$ and a constant, namely the model $Y=\beta X+\alpha+e$. Since $X \sim \mathrm{\nobreakspace N}(0,1)$ then $X$ and $X^{2}$ are uncorrelated and the linear projection takes the form $𝒫[Y \mid X]=X+1$. This is quite different from the true CEF $m(X)=$ $X+X^{2}$. The projection error equals $e=X^{2}-1$ which is a deterministic function of $X$ yet is uncorrelated with $X$. We see in this example that a projection error need not be a CEF error and a linear projection can be a poor approximation to the CEF.

**Note (addendum).** Mathematical completion: Using $𝔼[X] = 𝔼[X^{3}] = 0$, $𝔼[X^{2}] = 1$, and $𝔼[X^{4}] = 3$ for $X \sim \mathrm{N}(0, 1)$ (`hansen_2022_probabilitystatistics :: Theorem 5.4`), $\mathop{\mathrm{cov}}\nolimits(X, X^{2}) = 𝔼[X^{3}] - 𝔼[X]𝔼[X^{2}] = 0$, so `Theorem 2.10` gives $\beta = \mathop{\mathrm{cov}}\nolimits(X, X + X^{2})/\mathop{\mathrm{var}}\nolimits[X] = 1$, $\alpha = 𝔼[X + X^{2}] - 1 \cdot 0 = 1$, and mean squared approximation error $d(\beta, \alpha) = 𝔼[(X^{2} - 1)^{2}] = 𝔼[X^{4} - 2X^{2} + 1] = 2 \gt 0 = 𝔼[(Y - m(X))^{2}]$.

**Note.** Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1604-1604; manuscript p. 46-47.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (2.28 different regressor distributions)

**Depends on:** Definition 2.5, Definition (2.5 conditional expectation function)

**Statement.**
*[Figure 2.7: image not reproduced; see manuscript p. 47.]*
Figure 2.7: Conditional Expectation and Two Linear Projections

Another defect of linear projection is that it is sensitive to the marginal distribution of the regressors when the conditional mean is nonlinear. We illustrate the issue in Figure 2.7 for a constructed ${ }^{11}$ joint distribution of $Y$ and $X$. The thick line is the nonlinear CEF of $Y$ given $X$. The data are divided in two groups – Group 1 and Group 2 – which have different marginal distributions for the regressor $X$, and Group 1 has a lower mean value of $X$ than Group 2. The separate linear projections of $Y$ on $X$ for these two groups are displayed in the figure by the thin lines. These two projections are distinct approximations to the CEF. A defect with linear projection is that it leads to the incorrect conclusion that the effect of $X$ on $Y$ is different for individuals in the two groups. This conclusion is incorrect because in fact there is no difference in the conditional expectation function. The apparent difference is a by-product of linear approximations to a nonlinear expectation combined with different marginal distributions for the conditioning variables.

${ }^{11}$ The $X$ in Group 1 are N(2, 1), those in Group 2 are N(4, 1), and the conditional distribution of $Y$ given $X$ is $\mathrm{N}(m(X), 1)$ where $m(x)=2 x-x^{2} / 6$. The functions are plotted over $0 \leq x \leq 6$.

**Note (addendum).** Mathematical completion: Derive the exact closed-form linear projections for the two groups in Footnote 11 ($m(x) = 2x - x^{2}/6$, $Y \mid X \sim \mathrm{N}(m(X), 1){}$): for $X \sim \mathrm{N}(\mu, \sigma^{2})$ with $\sigma^{2} = 1$, Stein's lemma (`hansen_2022_probabilitystatistics :: Theorem 15.4`, or direct normal moments $𝔼[X^{2}] = \mu^{2} + 1$ and $\mathop{\mathrm{cov}}\nolimits(X, X^{2}) = 𝔼[X^{3}] - \mu 𝔼[X^{2}] = (\mu^{3} + 3\mu) - \mu(\mu^{2} + 1) = 2\mu$) together with `Result (2.25 equivalence of linear approximation and prediction)` and `Theorem 2.10` yields slope $\beta(\mu) = \frac{\mathop{\mathrm{cov}}\nolimits(X, m(X))}{\mathop{\mathrm{var}}\nolimits[X]} = 𝔼[m^{\prime}(X)] = 2 - \frac{\mu}{3}$ and intercept $\alpha(\mu) = 𝔼[m(X)] - \beta(\mu)\mu = \bigl(2\mu - \frac{\mu^{2} + 1}{6}\bigr) - \bigl(2\mu - \frac{\mu^{2}}{3}\bigr) = \frac{\mu^{2} - 1}{6}$. Evaluating at $\mu _ {1} = 2$ (Group 1) gives $𝒫 _ {1}[Y \mid 1, X] = \frac{1}{2} + \frac{4}{3}X$, whereas evaluating at $\mu _ {2} = 4$ (Group 2) gives $𝒫 _ {2}[Y \mid 1, X] = \frac{5}{2} + \frac{2}{3}X$—halving the linear projection slope from ${4}/3$ to ${2}/3$ purely from shifting $𝔼[X]$ under a common nonlinear CEF.

**Note.** Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1606-1609, 2176-2176; manuscript p. 47.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (2.29 individual returns to schooling)

**Depends on:** Definition (2.29 linear random coefficient model)

**Statement.**
For example, if $X$ is years of schooling and $Y$ is log wages, then $\eta$ is the individual-specific returns to schooling. If a person obtains an extra year of schooling, $\eta$ is the actual change in their wage. The random coefficient model allows the returns to schooling to vary in the population. Some individuals might have a high return to education (a high $\eta$ ) and others a low return, possibly 0, or even negative.

**Note.** Section 2.29 Random Coefficient Model. Source passage: Ch_02/Ch_02.md, lines 1615-1615; manuscript p. 48.

---

### Example (2.30 individual schooling effects)

**Depends on:** none

**Statement.**
Consider the effect of schooling on wages. The causal effect is the actual difference a person would receive in wages if we could change their level of education *holding all else constant*. This is specific to each individual as their employment outcomes in these two distinct situations are individual. The causal effect is unobserved because the most we can observe is their actual level of education and their actual wage, but not the counterfactual wage if their education had been different.

To be concrete suppose that there are two individuals, Jennifer and George, and both have the possibility of being high-school graduates or college graduates, and both would have received different wages given their choices. For example, suppose that Jennifer would have earned &#8203;\$10 an hour as a high-school graduate and &#8203;\$20 an hour as a college graduate while George would have earned &#8203;\$8 as a high-school graduate and &#8203;\$12 as a college graduate. In this example the causal effect of schooling is &#8203;\$10 a hour for Jennifer and &#8203;\$4 an hour for George. The causal effects are specific to the individual and neither causal effect is observed.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1652-1654; manuscript p. 49.

---

### Example (2.30 population average schooling effect)

**Depends on:** Definition 2.7, Example (2.30 individual schooling effects)

**Statement.**
The ACE is the population average of the causal effect. Extending our Jennifer \& George example, suppose that half of the population are like Jennifer and the other half are like George. Then the average causal effect of college on wages is $(10+4) / 2={\char"24} 7$ an hour.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1705-1705; manuscript p. 50.

---

### Example (2.30 selection by aptitude)

**Depends on:** Example (2.30 population average schooling effect), Result (2.30 random assignment and average causal effect)

**Statement.**
To illustrate, let's return to our example of Jennifer and George. Suppose that all high school students take an aptitude test. If a student gets a high (H) score they go to college with probability 3/4, and if a student gets a low (L) score they go to college with probability 1/4. Suppose further that Jennifer gets an aptitude score of H with probability 3/4, while George gets a score of H with probability 1/4. Given this situation, 62.5\% of Jennifer's will go to college ${ }^{12}$ while 37.5\% of George's will go to college ${ }^{13}$.

An econometrician who randomly samples 32 individuals and collects data on educational attainment and wages will find the wage distribution displayed in Table 2.3.

Table 2.3: Example Distribution

| &nbsp; | &#8203;\$8 | &#8203;\$10 | &#8203;\$12 | &#8203;\$20 | Mean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| High-School Graduate | 10 | 6 | 0 | 0 | &#8203;\$8.75 |
| College Graduate | 0 | 0 | 6 | 10 | &#8203;\$17.00 |
| Difference | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &#8203;\$8.25 |

Our econometrician finds that the average wage among high school graduates is &#8203;\$8.75 while the average wage among college graduates is &#8203;\$17.00. The difference of &#8203;\$8.25 is the econometrician's regression coefficient for the effect of college on wages. But &#8203;\$8.25 overstates the true ACE of &#8203;\$7. The reason is that college attendence is determined by an aptitude test which is correlated with an individual's causal effect. Jennifer has both a high causal effect and is more likely to attend college, so the observed difference in wages overstates the causal effect of college.

To visualize Table 2.3 examine Figure 2.8. The four points are the four education/wage pairs from the table, with the size of the points calibrated to the wage distribution. The two lines are the econometrician's regression line and the average causal effect. The Jennifer's in the population correspond to the points above the two lines, the George's in the population correspond to the points below the two lines. Because most Jennifer's go to College, and most George's do not, the regression line is tilted away from the average causal effect towards the two large points.

*[Figure 2.8: image not reproduced; see manuscript p. 51.]*
Figure 2.8: Average Causal Effect vs Regression

Our first lesson from this analysis is that we need to be cautious about interpreting regression coefficients as causal effects. Unless the regressors (e.g. education attainment) can be interpreted as randomly assigned it is inappropriate to interpret the regression coefficients causally.

${ }^{12}$ $ℙ[\mathit{college}\mid\mathit{Jennifer}]=ℙ[\mathit{college}\mid H]\thinspace ℙ[H\mid\mathit{Jennifer}]+ℙ[\mathit{college}\mid L]\thinspace ℙ[L\mid\mathit{Jennifer}]=(3/4)^{2}+(1/4)^{2}$.

${ }^{13}$ $ℙ[\mathit{college}\mid\mathit{George}]=ℙ[\mathit{college}\mid H]\thinspace ℙ[H\mid\mathit{George}]+ℙ[\mathit{college}\mid L]\thinspace ℙ[L\mid\mathit{George}]=(3/4)(1/4)+(1/4)(3/4)$.

**Note (addendum).** Mathematical completion: Note first that Table 2.3 displays the *expected population frequencies* scaled to $N = 32$ ($32 \times ℙ[D = d, Y = y]$, since in an actual random sample of ${32}$ individuals the cell counts follow a $\mathrm{Multinomial}(32; \frac{10}{32}, \frac{6}{32}, \frac{6}{32}, \frac{10}{32})$ distribution around Table 2.3). Applying the exact selection-bias decomposition from `Result (2.30 random assignment and average causal effect)` to Table 2.3 ($ℙ[D = 1] = \frac{1}{2}$, $ℙ[J \mid D = 1] = \frac{10}{16}$, $ℙ[J \mid D = 0] = \frac{6}{16}$) decomposes the observed difference ${\char"24}17.00 - {\char"24}8.75 = {\char"24}8.25$ into $\mathrm{ATT} = \frac{10}{16}(10) + \frac{6}{16}(4) = {\char"24}7.75$ plus baseline selection bias $𝔼[Y(0) \mid D = 1] - 𝔼[Y(0) \mid D = 0] = \bigl(\frac{10}{16}(10) + \frac{6}{16}(8)\bigr) - \bigl(\frac{6}{16}(10) + \frac{10}{16}(8)\bigr) = {\char"24}9.25 - {\char"24}8.75 = {\char"24}0.50$, while the remaining gap $\mathrm{ATT} - \mathrm{ACE} = (1 - ℙ[D = 1])(\mathrm{ATT} - \mathrm{ATU}) = \frac{1}{2}(7.75 - 6.25) = {\char"24}0.75$ arises from positive sorting on heterogeneous treatment gains ($\mathrm{ACE} + {\char"24}0.75 + {\char"24}0.50 = {\char"24}8.25$).

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1718-1720, 1687-1693, 1722-1729, 2178-2178, 2180-2180; manuscript p. 50-51.

---

### Example (2.30 conditioning on test scores)

**Depends on:** Example (2.30 selection by aptitude), Theorem 2.12

**Statement.**
Returning to our example, we require a variable $X$ which breaks the dependence between $D$ and $U$. In our example, this variable is the aptitude test score, because the decision to attend college was based on the test score. It follows that educational attainment and type are independent once we condition on the test score.

To see this, observe that if a student's test score is H the probability they go to college $(D=1)$ is 3/4 for both Jennifers and Georges. Similarly, if their test score is L the probability they go to college is 1/4 for both types. This means that college attendence is independent of type, conditional on the aptitude test score.

The conditional ACE depends on the test score. Among students who receive a high test score, 3/4 are Jennifers and 1/4 are Georges. Thus the conditional ACE for students with a score of H is $(3 / 4) \times 10+$ $(1 / 4) \times 4={\char"24} 8.50$. Among students who receive a low test score, 1/4 are Jennifers and 3/4 are Georges. Thus the ACE for students with a score of L is $(1 / 4) \times 10+(3 / 4) \times 4={\char"24} 5.50$. The unconditional ACE is the average, ACE $=(8.50+5.50) / 2={\char"24} 7$, because 50\% of students each receive scores of H and L.

Theorem 2.12 shows that the conditional ACE is revealed by a regression which includes test scores. To see this in the wage distribution, suppose that the econometrician collects data on the aptitude test score as well as education and wages. Given a random sample of 32 individuals we would expect to find the wage distribution in Table 2.4.

Define a dummy *highscore* to indicate students who received a high test score. The regression of wages on college attendance and test scores with their interaction is

$$
    𝔼[\mathit{wage} \mid \mathit{college}, \mathit{highscore}]=1.00 \mathit{highscore}+5.50 \mathit{college}+3.00 \mathit{highscore} \times \mathit{college}+8.50 . \qquad (2.56)
$$

The coefficient on *college*, &#8203;\$5.50, is the regression derivative of college attendance for those with low test scores, and the sum of this coefficient with the interaction coefficient &#8203;\$3.00 equals &#8203;\$8.50 which is the regression derivative for college attendance for those with high test scores. &#8203;\$5.50 and &#8203;\$8.50 equal the conditional causal effects as calculated above.

Table 2.4: Example Distribution 2
| &nbsp; | &#8203;\$8 | &#8203;\$10 | &#8203;\$12 | &#8203;\$20 | Mean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| High-School Graduate + High Test Score | 1 | 3 | 0 | 0 | &#8203;\$9.50 |
| College Graduate + High Test Score | 0 | 0 | 3 | 9 | &#8203;\$18.00 |
| High-School Graduate + Low Test Score | 9 | 3 | 0 | 0 | &#8203;\$8.50 |
| College Graduate + Low Test Score | 0 | 0 | 3 | 1 | &#8203;\$14.00 |


This shows that from the regression (2.56) an econometrician will find that the effect of college on wages is &#8203;\$8.50 for those with high test scores and &#8203;\$5.50 for those with low test scores with an average effect of &#8203;\$7 (because 50\% of students receive high and low test scores). This is the true average causal effect of college on wages. Thus the regression coefficient on *college* in (2.56) can be interpreted causally, while a regression omitting the aptitude test score does not reveal the causal effect of education.

**Note (addendum).** Mathematical completion: Verify the posterior type shares via Bayes' rule (`hansen_2022_probabilitystatistics :: Theorem 1.7`): with $X = \mathit{highscore} \in \lbrace0, 1\rbrace$, $ℙ[X = 1] = \frac{1}{2}(\frac{3}{4}) + \frac{1}{2}(\frac{1}{4}) = \frac{1}{2}$, $ℙ[\mathit{Jennifer} \mid X = 1] = \frac{(1/2)(3/4)}{1/2} = \frac{3}{4}$, and $ℙ[\mathit{Jennifer} \mid X = 0] = \frac{(1/2)(1/4)}{1/2} = \frac{1}{4}$, with strict overlap $p(1) = \frac{3}{4} \in (0, 1)$ and $p(0) = \frac{1}{4} \in (0, 1)$. Notice that (2.56) is the *fully interacted* (saturated) CEF in $(\mathit{college}, \mathit{highscore})$, which always identifies $\mathrm{ACE}(0) = 5.50$, $\mathrm{ACE}(1) = 8.50$, and $\mathrm{ACE} = 𝔼[5.50 + 3.00 X] = 7.00$; if one instead omitted the interaction $\mathit{highscore} \times \mathit{college}$ and projected $Y$ linearly onto $(1, \mathit{college}, \mathit{highscore})^{\prime}$, the variance-weighting formula under `Theorem 2.12` (Angrist (1998, Theorem 1)) would yield $\beta _ {\mathit{college}} = \frac{\frac{1}{2}p(1)(1 - p(1))(8.50) + \frac{1}{2}p(0)(1 - p(0))(5.50)}{\frac{1}{2}p(1)(1 - p(1)) + \frac{1}{2}p(0)(1 - p(0))}$, which equals ${\char"24}7.00$ here *only* because $p(1)(1 - p(1)) = \frac{3}{16} = p(0)(1 - p(0))$ is symmetric around ${1}/2$.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1802-1827; manuscript p. 53-54.

**Note (references).** (1) Angrist, Joshua D. (1998): “Estimating the labor market impact of voluntary military service using Social Security data on military applicants,” *Econometrica*, 66, 249-288. · [DOI 10.2307/2998558](https://doi.org/10.2307/2998558) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (2.32 identification of the mean)

**Depends on:** Definition 2.10

**Statement.**
Take, for example, the expectation $\mu=𝔼[Y]$. It is uniquely determined if $𝔼\vert Y\vert\lt\infty$, so $\mu$ is identified for the set $ℱ=\lbrace F: 𝔼\vert Y\vert\lt\infty\rbrace$.

**Note (addendum).** Mathematical completion: On $ℱ = \lbrace F \text{ on } ℝ : \int _ {ℝ} \vert y\vert\thinspace dF(y) \lt \infty\rbrace$ (where $Y$ itself is fully observed, so $M(F) = F$), Dynkin's $\pi\text{-}\lambda$ theorem ensures $F$ uniquely determines its Borel probability measure $\mu _ {F}$, so $g(F) := \int _ {ℝ} y\thinspace d\mu _ {F}(y) \in ℝ$ is a well-defined single-valued map on $ℱ$, whereas on the unrestricted set of all CDFs on $ℝ$, $𝔼[Y]$ fails to exist whenever $\int _ {0}^{\infty} y\thinspace dF(y) = \int _ {-\infty}^{0} \vert y\vert\thinspace dF(y) = +\infty$ (e.g., $Y \sim \mathrm{Cauchy}(0, 1){}$).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1862-1862; manuscript p. 55.

---

### Example (2.32 top-coded income)

**Depends on:** Definition 2.10

**Statement.**
As a case in point, consider the context of censoring. Let $Y$ be a random variable with distribution $F$. Instead of observing $Y$, we observe $Y^{\ast}$ defined by the censoring rule

$$
    Y^{\ast}=\left\lbrace\begin{array}{lr}
    Y & \text { if } Y \leq \tau \cr
    \tau & \text { if } Y\gt\tau .
    \end{array}\right.
$$

That is, $Y^{\ast}$ is capped at the value $\tau$. A common example is income surveys, where income responses are "top-coded" meaning that incomes above the top code $\tau$ are recorded as the top code. The observed variable $Y^{\ast}$ has distribution

$$
    F^{\ast}(u)=\left\lbrace\begin{array}{cc}
    F(u) & \text { for } u \leq \tau \cr
    1 & \text { for } u \geq \tau .
    \end{array}\right.
$$

We are interested in features of the distribution $F$ not the censored distribution $F^{\ast}$. For example, we are interested in the expected wage $\mu=𝔼[Y]$. The difficulty is that we cannot calculate $\mu$ from $F^{\ast}$ except in the trivial case where there is no censoring $ℙ[Y \geq \tau]=0$. Thus the expectation $\mu$ is not generically identified from the censored distribution.

**Note (printed slip).** The display for the censored distribution prints F*(u) = F(u) for u ≤ τ and F*(u) = 1 for u ≥ τ, so both branches cover u = τ. Because Y* never exceeds τ, F*(τ) = 1: read the first branch as u < τ.

**Note (addendum).** Mathematical completion (exact boundary condition $ℙ[Y \gt \tau] = 0$ and constructive proof of non-identification): Complementing the printed-slip note on $F^{\ast}(u) = F(u)\mathbb{1}\lbrace u \lt \tau\rbrace + \mathbb{1}\lbrace u \ge \tau\rbrace$ for $Y^{\ast} = \min(Y, \tau)$, refine the boundary condition printed as $\text{"}ℙ[Y \ge \tau] = 0$": if $ℙ[Y \gt \tau] = 0$ (i.e., $F(\tau) = 1$, even when $ℙ[Y = \tau] \gt 0$, such as $Y \equiv \tau$), then $Y^{\ast} = \min(Y, \tau) = Y$ $ℙ$-almost surely, so $F^{\ast} = F$ everywhere and $\mu = 𝔼[Y^{\ast}]$ *is* identified (though observe from $F^{\ast}$ alone one knows only $ℙ[Y^{\ast} = \tau] = ℙ[Y \ge \tau]$, so *certifying* $ℙ[Y \gt \tau] = 0$ from $F^{\ast}$ alone without prior support knowledge indeed requires $ℙ[Y^{\ast} = \tau] = ℙ[Y \ge \tau] = 0$!). Constructive proof of non-identification whenever $p _ {+} := ℙ[Y \gt \tau] = 1 - F(\tau) \gt 0$ (assuming $𝔼\vert Y\vert \lt \infty$): for every $c \gt \tau$, define $\tilde{F} _ {c}(u) := F(u)\mathbb{1}\lbrace u \lt \tau\rbrace + F(\tau)\mathbb{1}\lbrace\tau \le u \lt c\rbrace + \mathbb{1}\lbrace u \ge c\rbrace$, placing the censored upper mass $p _ {+}$ at $c$. Every $\tilde{F} _ {c}$ belongs to $\lbrace G : \int \vert y\vert\thinspace dG(y) \lt \infty\rbrace$ and generates the *identical* observable censored distribution $\tilde{F} _ {c}^{\ast} = F^{\ast}$, yet $𝔼 _ {\tilde{F} _ {c}}[Y] = 𝔼[Y\mathbb{1}\lbrace Y \le \tau\rbrace] + p _ {+}c$ spans the entire open half-line $(𝔼[Y^{\ast}], +\infty)$ as $c$ ranges over $(\tau, \infty)$ (Manski (2003, Chapter 1)).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1870-1888; manuscript p. 55-56.

**Note (references).** (1) Manski, Charles F. (2003): *Partial Identification of Probability Distributions*, Springer. · [DOI 10.1007/b97478](https://doi.org/10.1007/b97478)

---

### Example (2.32 censored normal distribution)

**Depends on:** Example (2.32 top-coded income), Definition 2.10

**Statement.**
A typical solution to the identification problem is to assume a parametric distribution. For example, let $ℱ$ be the set of normal distributions $Y \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. It is possible to show that the parameters ( $\mu, \sigma^{2}$ ) are identified for all $F \in ℱ$. That is, if we know that the uncensored distribution is normal we can uniquely determine the parameters from the censored distribution.

**Note (addendum).** Mathematical completion (omitted proof of parametric identification for censored normals): Let $𝒮 = \lbrace\mathrm{N}(\mu, \sigma^{2}) : \mu \in ℝ,\thinspace \sigma \gt 0\rbrace$ with fixed finite top-coding threshold $\tau \in ℝ$. For every $u \lt \tau$, the observable censored CDF satisfies $F^{\ast}(u) = F(u) = \Phi\bigl(\frac{u - \mu}{\sigma}\bigr) \in (0, 1)$, where $\Phi : ℝ \to (0, 1)$ is the standard normal CDF; since $\Phi^{\prime}(z) = (2\pi)^{-1/2}e^{-z^{2}/2} \gt 0$ everywhere on $ℝ$, $\Phi$ is strictly increasing with smooth inverse $\Phi^{-1} : (0, 1) \to ℝ$. Choosing any two distinct points $u _ {1} \lt u _ {2} \lt \tau$ gives $\Phi^{-1}(F^{\ast}(u _ {1})) = (u _ {1} - \mu)/\sigma \lt (u _ {2} - \mu)/\sigma = \Phi^{-1}(F^{\ast}(u _ {2}))$, uniquely determining $\sigma = \frac{u _ {2} - u _ {1}}{\Phi^{-1}(F^{\ast}(u _ {2})) - \Phi^{-1}(F^{\ast}(u _ {1}))} \gt 0$, $\sigma^{2}$, and $\mu = u _ {1} - \sigma\Phi^{-1}(F^{\ast}(u _ {1}))$ as explicit functionals of $F^{\ast}$.

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1890-1890; manuscript p. 56.

---

### Example (2.32 quantiles under censoring)

**Depends on:** Example (2.32 top-coded income), Definition 2.10, Definition (2.2 quantiles and percentiles)

**Statement.**
A pessimistic conclusion might be that it is impossible to identify parameters of interest from censored data without parametric assumptions. Interestingly, this pessimism is unwarranted. It turns out that we can identify the quantiles $q _ {\alpha}$ of $F$ for $\alpha \leq ℙ[Y \leq \tau]$. For example, if 20\% of the distribution is censored we can identify all quantiles for $\alpha \in(0,0.8)$.

**Note (addendum).** Mathematical completion (proof of quantile identification and atom/plateau boundary at $\tau$): Using the general quantile definition $q _ {\alpha}(F) := \inf\lbrace y \in ℝ : F(y) \ge \alpha\rbrace$ (`Definition (2.2 quantiles and percentiles)`, Footnote 6) and $F^{\ast}(u) = F(u)\mathbb{1}\lbrace u \lt \tau\rbrace + \mathbb{1}\lbrace u \ge \tau\rbrace$, note first that $F^{\ast}$ nonparametrically identifies the strict uncensored share $\alpha _ {-} := \lim _ {u \uparrow \tau} F^{\ast}(u) = ℙ[Y \lt \tau]$ (whereas $ℙ[Y \le \tau] = F(\tau)$ differs from $\alpha _ {-}$ if $F$ has a point mass at $\tau$). For every $\alpha \in (0, \alpha _ {-})$, there exists $u _ {0} \lt \tau$ with $F^{\ast}(u _ {0}) = F(u _ {0}) \ge \alpha$, so $\lbrace y \in ℝ : F(y) \ge \alpha\rbrace$ and $\lbrace y \in ℝ : F^{\ast}(y) \ge \alpha\rbrace$ share the same elements below $\tau$ and hence the exact same infimum $q _ {\alpha}(F) = q _ {\alpha}(F^{\ast}) \le u _ {0} \lt \tau$! At $\alpha = \alpha _ {-} \gt 0$, $\lbrace y \lt \tau : F(y) \lt \alpha _ {-}\rbrace = \lbrace y \lt \tau : F^{\ast}(y) \lt \alpha _ {-}\rbrace$ still yields $q _ {\alpha _ {-}}(F) = \sup\lbrace y \lt \tau : F^{\ast}(y) \lt \alpha _ {-}\rbrace = q _ {\alpha _ {-}}(F^{\ast}) \le \tau$. However, if $F$ has a point mass at $\tau$ ($\alpha _ {-} \lt F(\tau) \lt 1$), $F^{\ast}$ cannot distinguish $F(\tau) = 0.85$ (where $q _ {0.82}(F) = \tau$) from $\tilde{F}(\tau) = \alpha _ {-} = 0.80$ with mass shifted above $\tau$ (where $q _ {0.82}(\tilde{F}) \gt \tau$): thus for arbitrary $F$, $q _ {\alpha}(F)$ is nonparametrically identified for all $\alpha \in (0, ℙ[Y \lt \tau]]$, which coincides with $(0, ℙ[Y \le \tau]]$ whenever $ℙ[Y = \tau] = 0$ (continuous $F$ at $\tau$).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1894-1894; manuscript p. 56.

---

[Previous part](part_01.md) · End of [`examples_ch02`](../examples_ch02.md)
