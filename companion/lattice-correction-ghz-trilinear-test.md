# The lattice correction for the GHZ trilinear test

Julius Chandler, XTT

This note computes the scalar trilinear test on parity-normalized discrete Gaussian inputs, together with its leading correction for broad Gaussians. It is cited in Appendix A ("Correlated scales in the scalar trilinear test") of *A geometric lower bound for classical parallel repetition of the GHZ game*, where the sum $T_0$ for these inputs equals $4T_N$ in the notation below and tends to $2\sqrt3$.

The results and proofs in this note were produced by AI systems in research directed by the author at XTT.

Fix real centers $u,v$, put $w=u+v$, and let $j$ range over
$(u,v,w)$. Write $a_j(k)=\exp(-\pi(k-j)^2/N^2)$ and normalize each
parity separately by $f_j(k)=a_j(k)/\sum_{\ell\equiv k\bmod2}a_j(\ell)$.
For these inputs, define

```math
 T_N=\tfrac14\sum_{x,y}\bigl(f_u(x)f_v(y)f_w(x+y)\bigr)^{2/3}.
```

Truncation to finite intervals and renormalization recovers $T_N$ as a
limit of finite tests by dominated convergence. Put $t=e^{-\pi N^2/4}$.
As $N\to\infty$, uniformly in the two centers,

```math
 \frac{T_N}{\sqrt3/2}
 =1-\frac49t^2\bigl(\cos^2(\pi u)+\cos^2(\pi v)+\cos^2(\pi w)\bigr)
   +O(t^3).
```

In particular every sufficiently broad member lies strictly below the
threshold $\sqrt3/2$, that is, $T_N<\sqrt3/2$ for all sufficiently large $N$,
including choices of centers that vary with $N$.

**Proof.** Poisson summation on each parity coset gives its normalizing
mass as $N[1+2t(-1)^k\cos(\pi j)+O(t^4)]/2$.
Before the three normalizations, the product of the powered Gaussians is
the Gaussian with mean $(u,v)$ and quadratic form

```math
 Q=\begin{pmatrix}4/3&2/3\\2/3&4/3\end{pmatrix},\qquad
 Q^{-1}=\begin{pmatrix}1&-1/2\\-1/2&1\end{pmatrix}.
```

Its total lattice mass is $N^2(\sqrt3/2)(1+O(t^4))$, because the
minimum nonzero integral dual norm $a^2-ab+b^2$ is one.
Under the associated lattice probability, the means of
$\chi_1=(-1)^x$, $\chi_2=(-1)^y$, $\chi_3=(-1)^{x+y}$ are, respectively,
$2t\cos(\pi j)+O(t^3)$. Indeed the three shifted dual lattices have
two shortest vectors of squared norm $1/4$, namely
$\pm(1/2,0)$, $\pm(0,1/2)$, $\pm(1/2,1/2)$ in the respective cosets.
All other vectors have squared norm at least $3/4$. The Fourier phases
have modulus one, so the Gaussian tail estimates are uniform in the means.

Let $c_j=\cos(\pi j)$. The individual normalizing factors, after
removing $N/2$, contribute

```math
 (1+2t\chi_j c_j+O(t^4))^{-2/3}
   =1-\tfrac43t\chi_jc_j+\tfrac{20}{9}t^2c_j^2+O(t^3).
```

For two distinct characters their product equals the third one and has
mean $O(t)$. The cross terms therefore contribute $O(t^3)$.
Taking the mean of the product yields the displayed coefficient
$20/9-8/3=-4/9$. Finally,

```math
 4\bigl(c_u^2+c_v^2+c_w^2\bigr)-3
       =\left|1+e^{2\pi i u}+e^{-2\pi i v}\right|^2\ge0 .
```

The correction is uniformly at most $-t^2/3+O(t^3)$.

The leading term $T_N\to\sqrt3/2$ also proves the lower bound for
the GHZ rate directly from the trilinear test, after finite truncation.
This computation concerns the parity-normalized trilinear test. The
weighted sum–difference score uses an additional difference projection.
