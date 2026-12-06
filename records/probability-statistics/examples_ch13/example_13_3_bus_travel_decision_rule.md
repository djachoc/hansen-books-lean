[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.3 bus travel decision rule)

**Depends on:** Example (13.2 bus travel times), Definition (13.3 acceptance and rejection regions), Definition (13.3 test statistic and critical value)

**Statement.**
Take the bus route example. Suppose you investigate the hypotheses by conducting an experiment. You ride each bus once and record the time it takes to travel from home to the university. Let $X _ {1}$ and $X _ {2}$ be the two recorded travel times. You adopt the following decision rule: If the absolute difference in travel times is greater than $B$ minutes you will reject the hypothesis that the average travel times are the same, otherwise you will accept the hypothesis. The acceptance region $S _ {0}$ is the set $\left\lbrace\left\vert X _ {1}-X _ {2}\right\vert \leq B\right\rbrace$. The rejection region $S _ {1}$ is the set $\left\lbrace\left\vert X _ {1}-X _ {2}\right\vert\gt B\right\rbrace$. These sets are displayed in Figure 13.3. Since the alternative hypothesis is two-sided the rejection region is the union of two disjoint sets. To illustrate how decisions are made, three observation pairs $a, b$, and $c$ are displayed. Point $a$ satisfies $X _ {2}-X _ {1}\gt B$ so you "Reject $ℍ _ {0}$". Point $c$ satisfies $X _ {1}-X _ {2}\gt B$ so you also "Reject $ℍ _ {0}$". Point $b$ satisfies $\left\vert X _ {1}-X _ {2}\right\vert \leq B$ so you "Accept $ℍ _ {0}$".

In the bus route example we set $T=X _ {1}-X _ {2}$ and $C=\lbrace x\lt-B$ and $x\gt B\rbrace$.

*[Figure 13.3: image not reproduced; see manuscript p. 275.]*

Figure 13.3: Acceptance and Rejection Regions: Bus Travel Example

**Note (printed slip).** The bus example joins the two rejection tails with “and”. Read “or”, as in the absolute-difference rule and Figure 13.3.

**Note (addendum).** Mathematical completion: Complementing the union/intersection slip in $C = \lbrace x \in ℝ : x \lt -B \text{ or } x \gt B\rbrace$, the geometric claim that $S _ {1} = \lbrace(x _ {1}, x _ {2}) \in ℝ^{2} : \vert x _ {1} - x _ {2}\vert \gt B\rbrace = \lbrace x _ {1} - x _ {2} \lt -B\rbrace \cup \lbrace x _ {1} - x _ {2} \gt B\rbrace$ is the union of two **disjoint** sets (with nonempty acceptance strip $S _ {0} = \lbrace\vert x _ {1} - x _ {2}\vert \le B\rbrace$) requires $B \ge 0$ (if $B \lt 0$, the two open half-planes overlap on $\lbrace\vert x _ {1} - x _ {2}\vert \lt -B\rbrace$, $S _ {1} = ℝ^{2}$, and $S _ {0} = \emptyset$).

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 63-63, 83-83, 87-89; manuscript p. 273-275.
