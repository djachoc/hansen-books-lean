[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.3 common normalized second-order kernels)

**Depends on:** Definition 19.1, Definition 19.2

**Statement.**
There are a large number of functions which satisfy Definition 19.1, and many are programmed as options in statistical packages. We list the most important in Table 19.1 below: the **Rectangular**, **Gaussian**, **Epanechnikov**, **Triangular**, and **Biweight** kernels. In practice it is unnecessary to consider kernels beyond these five. For nonparametric regression we recommend either the Gaussian or Epanechnikov kernel, and either will give similar results. In Table 19.1 we express the kernels in normalized form.

Table 19.1: Common Normalized Second-Order Kernels
| Kernel | Formula | $R _ {K}$ |
| :--- | :--- | :--- |
| Rectangular | $K(u)=\left\lbrace\substack{\frac{1}{2 \sqrt{3}}\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{3}\cr \text { otherwise }}\right.$ | $\frac{1}{2 \sqrt{3}}$ |
| Gaussian | $K(u)=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{u^{2}}{2}\right)$ | $\frac{1}{2 \sqrt{\pi}}$ |
| Epanechnikov | $K(u)=\left\lbrace\substack{\frac{3}{4 \sqrt{5}}\left(1-\frac{u^{2}}{5}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{5}\cr \text { otherwise }}\right.$ | $\frac{3 \sqrt{5}}{25}$ |
| Triangular | $K(u)=\left\lbrace\substack{\frac{1}{\sqrt{6}}\left(1-\frac{\lvert u \rvert}{\sqrt{6}}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{6}\cr \text { otherwise }}\right.$ | $\frac{\sqrt{6}}{9}$ |
| Biweight | $K(u)=\left\lbrace\substack{\frac{15}{16 \sqrt{7}}\left(1-\frac{u^{2}}{7}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{7}\cr \text { otherwise }}\right.$ | $\frac{5 \sqrt{7}}{49}$ |

**Note (printed slip).** In Table 19.1, the Biweight kernel formula prints $(1 - u^2/7)$ without the outer square; read $K(u) = \frac{15}{16\sqrt{7}}(1 - u^2/7)^2$ for $\vert u\vert \lt \sqrt{7}$ so that the kernel integrates to ${1}$, has unit variance, and has roughness $R _ K = 5\sqrt{7}/49$.

**Note (addendum).** Mathematical completion: With the squared-factor repair $K(u) = \frac{15}{16\sqrt{7}}(1 - u^{2}/7)^{2}\mathbb{1}\lbrace\vert u\vert \lt \sqrt{7}\rbrace$ on the Biweight row, the four compactly supported kernels in Table 19.1 are obtained from canonical $[-1, 1]$ kernels $K _ {0}$ via $K(u) = \sigma _ {0}K _ {0}(\sigma _ {0}u)$ using $\sigma _ {0}^{2} = \int _ {-1}^{1} v^{2}K _ {0}(v)\thinspace dv$ equal to ${1}/3$ (Rectangular $\frac{1}{2}\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), ${1}/5$ (Epanechnikov $\frac{3}{4}(1 - v^{2})\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), ${1}/6$ (Triangular $(1 - \vert v\vert)\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), and ${1}/7$ (Biweight $\frac{15}{16}(1 - v^{2})^{2}\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), while the Gaussian kernel is $\phi(u) = (2\pi)^{-1/2}e^{-u^{2}/2}$ ($\sigma _ {0}^{2} = 1$; cf. `hansen_2022_probabilitystatistics :: Definition (17.3 common normalized kernels)`). Their regularity classes govern the smoothness of $\widehat{m} _ {\mathrm{nw}}(x)$ and $\widehat{m} _ {\mathrm{LL}}(x)$ in $x$: Rectangular is piecewise constant with jumps at $\pm\sqrt{3}$; Epanechnikov and Triangular are Lipschitz ($C^{0,1}(ℝ){}$) with derivative jumps at $\lbrace\pm\sqrt{5}\rbrace$ and $\lbrace0, \pm\sqrt{6}\rbrace$; Biweight is $C^{1,1}(ℝ)$ with second-derivative jumps at $\pm\sqrt{7}$; and Gaussian is $C^{\infty}(ℝ)$ and strictly positive everywhere.

**Note.** The third column of Table 19.1 reports the kernel roughness $R _ K = \int _ {-\infty}^{\infty} K(u)^2 du$, defined formally in Theorem 19.2. Chapter 17 of *Probability and Statistics for Economists* provides further discussion of kernel functions. Section 19.3 Kernel Regression. Source passage: Ch_19/Ch_19.md, lines 66-66, 82-89; manuscript p. 673-674.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
