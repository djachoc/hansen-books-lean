[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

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
