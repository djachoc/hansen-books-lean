[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.6 regression plane and SSE contours)

**Depends on:** Definition 3.1, Definition (3.4 sum of squared errors)

**Statement.**
To illustrate, Figure 3.2 displays a scatter plot of 100 triples $\left(Y _ {i}, X _ {1 i}, X _ {2 i}\right)$. The regression function $x^{\prime} \beta=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}$ is a 2-dimensional surface and is shown as the plane in Figure 3.2.

The sum of squared errors $\mathop{\mathrm{SSE}}\nolimits(\beta)$ is a function of the vector $\beta$. For any $\beta$ the error $Y _ {i}-X _ {i}^{\prime} \beta$ is the vertical distance between $Y _ {i}$ and $X _ {i}^{\prime} \beta$. This can be seen in Figure 3.2 by the vertical lines which connect the observations to the plane. As in the single regressor case these vertical lines are the errors $e _ {i}=Y _ {i}-$ $X _ {i}^{\prime} \beta$. The sum of squared errors is the sum of the 100 squared lengths.

As in the single regressor case this is a quadratic function in $\beta$. The difference is that in the multiple regressor case this is a vector-valued quadratic function. To visualize the sum of squared errors function Figure 3.3(a) displays $\mathrm{SSE}(\beta)$. Another way to visualize a 3-dimensional surface is by a contour plot. A contour plot of the same $\mathop{\mathrm{SSE}}\nolimits(\beta)$ function is shown in Figure 3.3(b). The contour lines are points in the $\left(\beta _ {1}, \beta _ {2}\right)$ space where $\mathop{\mathrm{SSE}}\nolimits(\beta)$ takes the same value. The contour lines are elliptical because $\mathop{\mathrm{SSE}}\nolimits(\beta)$ is quadratic.

*[Figure 3.2: image not reproduced; see manuscript p. 66.]*
Figure 3.2: Regression with Two Variables

*[Figure 3.3: image not reproduced; see manuscript p. 67.]*
(a) Sum of Squared Error Function    (b) SSE Contour
Figure 3.3: SSE with Two Regressors

Returning to the example sum of squared errors function $\mathop{\mathrm{SSE}}\nolimits(\beta)$ displayed in Figure 3.3, the least squares estimator $\widehat{\beta}$ is the the pair $\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ which minimize this function; visually it is the low spot in the 3-dimensional graph, and is marked in Figure 3.3(b) as the center point of the contour plots.

**Note (printed slip).** Section 3.6 says that with several regressors the sum of squared errors “is a vector-valued quadratic function”. SSE(β) is a scalar; read: a quadratic function of the vector β.

**Note (addendum).** Mathematical completion: By the Pythagorean quadratic identity $\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) + (\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta})$ (`Theorem 3.1`), when $k = 2$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2$ so $𝑿^{\prime}𝑿 = 𝑯\mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \lambda _ {2})𝑯^{\prime} \gt 0$ ($\lambda _ {1}, \lambda _ {2} \gt 0$, $𝑯^{\prime}𝑯 = 𝑰 _ {2}$; item 4 of `Theorem A.4`), setting rotated coordinates $z := 𝑯^{\prime}(\beta - \widehat{\beta})$ rewrites each contour $\lbrace\beta \in ℝ^{2} : \mathop{\mathrm{SSE}}\nolimits(\beta) = c\rbrace$ as $\lambda _ {1}z _ {1}^{2} + \lambda _ {2}z _ {2}^{2} = c - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$, which is empty for $c \lt \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$, the singleton $\lbrace\widehat{\beta}\rbrace$ at $c = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$, and a non-degenerate ellipse with semi-axes $\sqrt{(c - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}))/\lambda _ {j}}$ for every $c \gt \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$ (degenerating into parallel lines if $\mathop{\mathrm{rank}}\nolimits(𝑿) = 1$).

**Note.** Section 3.6 Solving for Least Squares with Multiple Regressors. Source passage: Ch_03/Ch_03.md, lines 166-168, 176-179, 203-205, 215-215; manuscript p. 65-67.
