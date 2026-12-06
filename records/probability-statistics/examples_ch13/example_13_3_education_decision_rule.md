[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.3 education decision rule)

**Depends on:** Example (13.2 early childhood education), Definition (13.3 acceptance and rejection regions), Definition (13.3 test statistic and critical value)

**Statement.**
Take the early childhood education example. To investigate you find ${2} n$ adults who were raised in similar settings to one another, of whom $n$ attended an early childhood education program. You interview the individuals and (among other questions) determine their current wage earnings. You decide to test the null hypothesis by comparing the average wages of the two groups. Let $\bar{W} _ {1}$ be the average wage in the early childhood education group, and let $\bar{W} _ {2}$ be the average wage in the remaining sample. You decide on the following decision rule. If $\bar{W} _ {1}$ exceeds $\bar{W} _ {2}$ by some threshold, e.g. &#8203;\$A/hour, you reject the null hypothesis that the average in the population is the same; if the difference between $\bar{W} _ {1}$ and $\bar{W} _ {2}$ is less than &#8203;\$A/hour you accept the null hypothesis. The acceptance region $S _ {0}$ is the set $\left\lbrace\bar{W} _ {1}-\bar{W} _ {2} \leq A\right\rbrace$. The rejection region $S _ {1}$ is the set $\left\lbrace\bar{W} _ {1}-\bar{W} _ {2}\gt A\right\rbrace$.

To illustrate, Figure 13.2 displays the acceptance and rejection regions for this example by a plot in $\left(\bar{W} _ {1}, \bar{W} _ {2}\right)$ space. The acceptance region is the light shaded area and the rejection region is the dark shaded region. These regions are rules: they represent how a decision is determined by the data. For example two observation pairs $a$ and $b$ are displayed. Point $a$ satisfies $\bar{W} _ {1}-\bar{W} _ {2} \leq A$ so you "Accept $ℍ _ {0}$". Point $b$ satisfies $\bar{W} _ {1}-\bar{W} _ {2}\gt A$ so you "Reject $ℍ _ {0}$".

*[Figure 13.2: image not reproduced; see manuscript p. 274.]*

Figure 13.2: Acceptance and Rejection Regions: Early Childhood Education Example

In the education example we set $T=\bar{W} _ {1}-\bar{W} _ {2}$ and $c=A$. 

**Note (addendum).** Mathematical completion: Here the ${2}n$-observation sample $(W _ {1,1}, \dots, W _ {1,n}, W _ {2,1}, \dots, W _ {2,n}) \in ℝ^{n} \times ℝ^{n}$ ($n \ge 1$) consists of two group samples with sample means $\bar{W} _ {g} = \frac{1}{n}\sum _ {i=1}^{n}W _ {g,i}$ ($g \in \lbrace1, 2\rbrace$), and for any threshold $A \in ℝ$, $S _ {1} = \lbrace(w _ {1}, w _ {2}) \in ℝ^{n} \times ℝ^{n} : \bar{w} _ {1} - \bar{w} _ {2} \gt A\rbrace$ and $S _ {0} = ℝ^{2n} \setminus S _ {1}$ form a Borel-measurable open/closed half-space partition of $ℝ^{2n}$.

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 59-61, 65-67, 82-82; manuscript p. 273-274.
