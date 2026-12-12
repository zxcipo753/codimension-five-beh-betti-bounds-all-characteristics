# Individual Betti numbers in codimension five

Peiwei Wu and [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author)  
December 13, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex)

## Results

Let $M$ be a nonzero finite-length graded module over $S=k[x_1,\ldots,x_5]$ with the standard grading. The field is arbitrary, including characteristic two.

- **Theorem 1.1.** The third differential has rank at least four and $\beta_2,\beta_3\ge 9$. A failure of $\beta_2\ge 10$ requires initial ranks $(p,p+5,9)$ with $p\ge 2$ and differential ranks $(r_2,r_3)=(5,4)$. The corresponding bundle bound is rank at least four for isolated nonzero second intermediate cohomology on projective four-space.
- **Theorem 1.2.** Artinian almost complete intersections in regular local rings of dimension $c\ge 2$ satisfy $\beta_2\ge\binom c2$. In five variables every homogeneous Artinian cyclic quotient satisfies $\beta_2\ge10$.
- **Theorem 1.3.** One generator degree and one first-relation degree suffice for $\beta_2\ge10$, with arbitrary later shifts. The bound persists in a neighborhood of these normalized degrees for each fixed $p$. Duality gives the reversed result for $\beta_3$. Pure resolutions satisfy all six individual bounds.
- **Theorem 1.4.** Graded doubling and a rank-four exterior-square inequality constrain the Hilbert function coefficient by coefficient.

The unrestricted middle bounds of ten remain open here. The length-7,652 formal table violates graded doubling. The length-368 table passes the stated numerical tests and has no established realization.

## Files

| File | Contents |
| --- | --- |
| [main.tex](main.tex) | Manuscript with bibliography and certificate specifications |
| [main.pdf](main.pdf) | Compiled paper |
| [verify_codim5_core.py](verify_codim5_core.py) | Initial-shift certificate, convex hulls, pure diagrams and module examples |
| [verify_common_degree_ext.py](verify_common_degree_ext.py) | Graded tests, moment and two-generator certificates, Tor calculations and presentation searches |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Preprint metadata |

## Build and verify

Build from the repository root with Tectonic.

```sh
tectonic main.tex
```

The verification programs require Python 3.8 or later and use only the standard library. Run each in both modes.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_codim5_core.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_codim5_core.py
OMP_NUM_THREADS=1 python3 -W error -I -B verify_common_degree_ext.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_common_degree_ext.py
```

Each pair produces byte-identical standard output ending in `PASS`. The expected SHA-256 digests on a system with LF line endings are

| Program | Bytes | SHA-256 |
| --- | ---: | --- |
| Core | 6,044 | `d0052dc06f3fc95263c9d287055bac58169b46184528fc3bb47c3c00221e5cbf` |
| Common degrees | 7,647 | `1465634812e390244e3fd862dba8ba11f62c36529de162f1236dc27f5cc34104` |

Appendix B describes the exact arithmetic, the 51 and 61 named negative controls, and the scope of the computations. The geometric and homological arguments, convexity estimates and limiting arguments are proved in the paper.
