[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.11 transformed supports)

**Depends on:** Definition 2.10

**Statement.**
First consider the support. If $𝒳$ is the support of $X$, and $g: 𝒳 \rightarrow 𝒴$ then $𝒴$ is the support of $Y$. For example, if $X$ has support $[0,1]$ and $g(x)=1+2 x$ the support for $Y=g(X)$ is $[1,3]$. If $X$ has support $ℝ _ {+}$ and $g(x)=\log x$ then $Y=g(X)$ has support $ℝ$.

**Note (addendum).** Mathematical completion: Here $𝒴$ must be the *image* $g(𝒳)$ (surjective onto $𝒴$), and under the closed topological support convention $\mathop{\mathrm{supp}}\nolimits(ℙ _ {Y}) = \overline{g(\mathop{\mathrm{supp}}\nolimits(ℙ _ {X}))}$ when $g$ is continuous on $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ (since continuous images of noncompact closed sets need not be closed, e.g., $g(x) = e^{-x}$ maps $[0, \infty)$ onto $(0, 1]$ with topological support $[0, 1]$). Also, in the second example $g(x) = \log x$ requires strictly positive inputs $x \in (0, \infty)$, so $ℝ _ {+}$ here denotes $(0, \infty)$ (or ${0}$ is excluded as a probability-zero boundary point).

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 394-394; manuscript p. 34.
