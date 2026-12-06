[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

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
