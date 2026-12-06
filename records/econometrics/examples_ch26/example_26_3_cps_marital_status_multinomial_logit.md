[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.3 CPS marital status multinomial logit)

**Depends on:** Example (26.2 CPS marital status probabilities), Definition (26.3 simple multinomial logit), Definition (26.3 multinomial logit MLE)

**Statement.**
To illustrate, we estimate the marriage status example of the previous section using multinomial logit and display the estimated response probabilities in Figure 26.1(b). The estimates are similar to the binary choice estimates in panel (a) but by construction sum to one.

**Note (addendum).** Mathematical completion: Using the same ${4}$-dimensional spline basis $z(x) = (1, x, x^{2}, (x - 40) _ {+}^{2})'$ across $J = 4$ marital categories under base normalization $\beta _ {4} = 0$, multinomial logit estimates $(J - 1) \times 4 = 12$ free parameters jointly, enforcing $\widehat{P} _ {j}(x) \in (0, 1)$ and $\sum _ {j=1}^{4}\widehat{P} _ {j}(x) = 1$ identically for every $x \in ℝ$ while also matching sample category shares $\frac{1}{n}\sum _ {i=1}^{n}\widehat{P} _ {j}(X _ {i}) = \frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} = j\rbrace$ via the intercept score equations.

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 109-109; manuscript p. 832.
