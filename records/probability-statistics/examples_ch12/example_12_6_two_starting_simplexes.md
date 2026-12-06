[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.6 two starting simplexes)

**Depends on:** Procedure (12.6 Nelder-Mead), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.6(a) \& (b) display Nelder-Mead searches starting with two different initial simplex sets. Panel (a) shows a search starting with a simplex in the lower right corner marked as "1". The first two iterations are expansion steps followed by a reflection step which yields the set "4". At that point the algorithm makes a left turn, which requires two contraction steps (to "6"). This is followed by reflection and contraction steps (to "8"), and four reflection steps (to "12"). This is followed by a contraction and reflection step, leading to "14" which is a small set containing the global minimum. The simplex set is still quite wide and has not yet terminated but it is difficult to display further iterations on the figure.

Figure 12.6(b) displays the Nelder-Mead search starting with a large simplex covering most of the relevant parameter space. The first eight iterations are all contraction steps (to "9"), followed by three reflection steps (to "12"). At this point the simplex is a small set containing the global minimum.

**Note.** Both runs use the same scaled t likelihood surface as the wage-grid example. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 620-622; manuscript p. 266.
