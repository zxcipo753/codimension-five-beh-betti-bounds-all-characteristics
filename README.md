# Individual Betti numbers in codimension five

Peiwei Wu and [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author)

December 13, 2026

[Read the paper](main.pdf) | [Manuscript source](main.tex) | [Citation](CITATION.cff) | [Preprint metadata](.zenodo.json)

## Individual bounds

Let $M$ be a nonzero finite-length graded module over the standard polynomial ring $S=k[x_1,\ldots,x_5]$. Write $p=\beta_0(M)$, $t=\beta_5(M)$ and $r_i=\operatorname{rank}d_i$ for the differential ranks of the minimal resolution.

**Theorem 1.1** applies with arbitrary shifts. Each individual implication is independent of the opposite end.

| Field | Hypothesis | Conclusion |
| --- | --- | --- |
| Any | $p\le 2$ | $\beta_2\ge 10$ |
| Any | $t\le 2$ | $\beta_3\ge 10$ |
| $\operatorname{char}k\ne 2$ | $p\le 3$ | $\beta_2\ge 10$ |
| $\operatorname{char}k\ne 2$ | $t\le 3$ | $\beta_3\ge 10$ |
| Any | $\min(p,t)\le 4$ | $\beta_2+\beta_3\ge 19$ |

All six Buchsbaum-Eisenbud-Horrocks bounds follow if both ends are at most three and two is invertible. They also follow in every characteristic when the middle totals agree and either end is at most four, including for self-dual modules in this range.

**Theorem 1.2** gives $r_3\ge 4$ and $\beta_2,\beta_3\ge 9$ over every field. A failure at position two requires $(\beta_1,\beta_2,r_2,r_3)=(p+5,9,5,4)$. It requires $p\ge 4$ outside characteristic two and $p\ge 3$ in characteristic two. At $p=3$ it further requires $r_4\ge 7$, $t\ge 2$, and linear rank at most four for every row combination of $d_1$, even after extending the field. At $p=4$ it requires $r_4\ge 6$. The conclusions reverse for $\operatorname{Ext}^5_S(M,S)$. The unrestricted individual bounds remain open here.

## Methods and further results

- **Theorems 1.3 and 1.4** give $\beta_2\ge\binom c2$ for Artinian almost complete intersections in regular local rings of dimension $c\ge 2$, including mixed characteristic, and $\beta_2\ge 10$ in five variables for every homogeneous Artinian cyclic quotient. One common generator degree and one common first-relation degree suffice at any generator count. This persists under small relative perturbations at fixed $p$. Duality yields the opposite bound, and pure resolutions satisfy all six bounds.
- **Theorem 1.5 and Corollary 1.6** give graded doubling, determinant reflection in rank four, and a lower bound of four on the rank of a bundle on projective four-space with isolated nonzero second intermediate cohomology. The formal table of length 7,652 fails doubling. The table of length 368 passes both graded tests. The two-generator theorem excludes it and every vector beginning $(2,7,9)$.
- **Theorem 1.7** gives the coefficientwise lower bound $[H^2_*(\bigwedge^2 E)]\succeq [W]+[D_3]$ at every width and in every characteristic. Here $E=\ker\widetilde d_2$, $K=\operatorname{im}d_1$, $W=\ker(\operatorname{Sym}^2K\to\operatorname{Sym}^2 F_0)$ and $D_i=\operatorname{im}(d_i\otimes M)$. At width five and middle rank four the exact length identity has four nonnegative terms in $P_0=\ell D_2+\ell I+\ell D_3+\ell\ker(C_0\to B_0)$, since $\ker\gamma=D_3$ after interchanging factors.
- **Theorem 1.8** concerns ungraded finite-length modules over $S_{\mathfrak m}$ with $p+5$ minimal relations. Put $L=\ell M$, $s=\ell\operatorname{Sym}^2 M$ and $a=\ell\bigwedge^2 M$. Multiplicative duality on a width-four cover $M=D/Rv$ gives a surjection $\operatorname{Sym}^3 V_e\twoheadrightarrow C_e^\vee$ for $V_e=vD/Rve$ and $C_e=\ker(e:Rv\to\operatorname{Sym}^2D)$. In every characteristic $s\le L$ at two rows, $s<7L/5$ and $a\le 3L/5$ at three rows, and $s<11L/6$ at four rows.
- The pencil of two rows computes $L-s$ as a splitting multiplicity. Further tests use cyclic quotients, overlapping column sets and nilpotence of the kernel of a cover. Appendix A proves the finite-length case of positive Boij-Soderberg decomposition.

## Building the manuscript

Build [main.tex](main.tex) with `tectonic main.tex`. The bibliography is included in the source.

## Standalone verification

Appendix B specifies the scope of each computation. The four programs require Python 3.8 or later and only the standard library.

| Program | Scope | Named negative controls | Output bytes |
| --- | --- | ---: | ---: |
| [verify_codim5_core.py](verify_codim5_core.py) | 118-leaf certificate, convex hulls, pure diagrams, Koszul tables and bundle examples | 51 | 6,044 |
| [verify_common_degree_ext.py](verify_common_degree_ext.py) | Graded tests, moments, independent 37-leaf common-degree argument, Tor and presentation searches | 61 | 7,647 |
| [verify_p2_asymmetric.py](verify_p2_asymmetric.py) | 148 two- and three-row inputs, 36 detailed power and projection checks, 16 reconstructions, pencil and Koszul weight calculations | 74 | 2,488 |
| [verify_p3_cubic_duality.py](verify_p3_cubic_duality.py) | 60 covers, 628 omitted-column inputs (216 homogeneous inputs and 412 mixed-degree inputs), 20 detailed cases with 16 reconstructions, quartic evaluations and the linear exterior-length example | 91 | 1,039 |

The fourth program classifies columns by their term degrees before reduction in $D$. A separate check in §16.5 compares $Rv$ with the span of the homogeneous components of $v$ over $R$. Of the 412 mixed-degree inputs, 336 give a non-graded cyclic kernel $Rv$ in the given cover and 76 give a graded $Rv$. Those 76 include 29 with homogeneous image in $D$.

For three rows, write $\rho_j=\ell(v\mathsf S_{j-1}(D))$, $r=\ell(Rve_0)$ and $z=\ell(vD/(Rve_0+Rve_1))$, the final flag length. The fourth program checks $\rho_1=\rho_4$, $\rho_2=\rho_3$ and two numerical upper bounds on $\ell C_{e_0}$,

$$
\rho_1-r\le\ell\operatorname{Sym}^3(D/Re_0),\qquad
\rho_1-r\le\rho_2-r+2z.
$$

The first bound uses the cube of $D/Re_0$, which maps onto the cube of $V_{e_0}$. The program does not construct the trace, form $\operatorname{Sym}^3 V_{e_0}$ or compute the rank of (6.2). Proposition 6.2 proves multiplicative duality and Theorem 6.4 proves the cubic surjection.

The two detailed samples overlap. The reconstructions use the cohomology identities in the paper. The computations test finite cases and exact certificates. The proofs for arbitrary shifts use no search cutoff.

```sh
export OMP_NUM_THREADS=1
for program in verify_codim5_core.py verify_common_degree_ext.py verify_p2_asymmetric.py verify_p3_cubic_duality.py
do
    python3 -W error -I -B "$program"
    python3 -O -W error -I -B "$program"
done
for program in verify_p2_asymmetric.py verify_p3_cubic_duality.py
do
    python3 -W error -I -B "$program" --mode primary
    python3 -W error -I -B "$program" --mode independent
done
```

For each program the listed invocations produce byte-identical standard output ending in `PASS`. The last two compare both computational paths by default and report a separate digest of the canonical sorted-key ASCII JSON payload.

| Program | SHA-256 of standard output with LF endings |
| --- | --- |
| Core | `d0052dc06f3fc95263c9d287055bac58169b46184528fc3bb47c3c00221e5cbf` |
| Common degrees | `1465634812e390244e3fd862dba8ba11f62c36529de162f1236dc27f5cc34104` |
| Two generators | `b2888dc025a4695d4eac56922ee62c7e6697dfff340fde9570b398622f274b15` |
| Cubic duality | `f2066e7f4f1ce433947a6ccd4fbfd5a3e5d23f647887da77745d5bbac7c30ae3` |

| Program | SHA-256 of canonical payload |
| --- | --- |
| Two generators | `003b243e89531fdb458047e25a7600f76717355ae65ac3ee66136e2208134aae` |
| Cubic duality | `38ea79d8aeeed85115b85aef4c70a65ab9a7116186a1dca16b2ca232d8cfaa1b` |

The four registries of named negative controls contain $51+61+74+91=277$ entries in total. Programs (iii) and (iv) share their first 74 controls, giving **203 distinct registry entries** across the four files.

Each program has syntax-tree counts `0/0/0/0` for assertions, floating-point or complex literals, true division, and disallowed imports or calls, respectively. The two programs with separate modes additionally allow `json` for serialization, `hashlib` for hashing and `sys` for command-line parsing. Explicit exceptions keep the checks active under optimization.
