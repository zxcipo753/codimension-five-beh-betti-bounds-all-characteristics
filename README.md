# Middle Betti numbers in dimension five

Peiwei Wu and [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author)

December 13, 2026, expanded December 29, 2026

[Read the paper](main.pdf) | [Manuscript source](main.tex) | [Citation](CITATION.cff) | [Preprint metadata](.zenodo.json)

[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25134267) | [Checksums](SHA256SUMS.txt)

## The middle sum

Let $M$ be a nonzero finite-length module over a five-dimensional regular local ring $R$. Write $p=\beta_0(M)$, $t=\beta_5(M)$ and $r_i=\operatorname{rank} d_i$ in its minimal free resolution.

**Theorem 1.1.** If $2$ is a unit in $R$, then

$$
\beta_2(M)+\beta_3(M)\ge 20.
$$

The residue field attains equality. The only middle pair at equality is $(10,10)$. If $\beta_2=9$, the opposite presentation has width $r_4\ge8$, so $\beta_3\ge12$. Reversing the dual resolution gives the same conclusion at the other end. No grading or bound on $p,t$ is needed. The result includes ramified mixed characteristic with odd residue characteristic.

Sections 2–5 compute an integral Euler characteristic and identify the symmetric section cokernel at one end with a dual kernel at the other. For a minimal presentation of $V$ with kernel bundle $G_V$ on the punctured spectrum, put $\delta(V)=\ell H^1(\bigwedge^2G_V)-\ell\operatorname{Sym}^2 V$. Equation (5.1) compares $\delta(M)$ and $\delta(M')$, where $M'=\operatorname{Ext}^5_R(M,R)$. Lemma 5.2 proves strict positivity at widths at least six. Equation (5.6) applies to every finite-colength width-four cover obtained by retaining columns of the opposite presentation after a change of basis.

**Open cases.** The two unrestricted individual inequalities and the unrestricted middle sum in residue characteristic two remain unresolved here.

## Individual bounds

**Theorem 1.2** gives $r_3\ge4$ and $\beta_2,\beta_3\ge9$ over every such ring. Failure at position two forces $(\beta_1,\beta_2,r_2,r_3)=(p+5,9,5,4)$.

**Theorem 1.3** gives the following bounds.

| Ring | Hypothesis | Conclusion |
| --- | --- | --- |
| Any | $p\le2$ | $\beta_2\ge10$ |
| Any | $t\le2$ | $\beta_3\ge10$ |
| $2$ invertible | $p\le3$ | $\beta_2\ge10$ |
| $2$ invertible | $t\le3$ | $\beta_3\ge10$ |
| Any | $\min(p,t)\le4$ | $\beta_2+\beta_3\ge19$ |

**Theorem 1.4** uses the entry ideal $J$ of a relation among the columns of $d_1$. At three rows and residue characteristic two it suffices that $2\in J$ and the entries span at least four cotangent directions. At four rows with two invertible it suffices that $J=\mathfrak m$. Section 7 gives a tensor-length bound and a rank estimate at width equal to the dimension for $d\ge5$.

**Theorem 1.5** applies over the standard polynomial ring $S=k[x_1,\ldots,x_5]$ over any field. With generators of one degree and any mixture of linear and quadratic first relations, $\beta_2\ge10$ for arbitrary $p,t$. The reversed hypothesis gives $\beta_3\ge10$.

## Further graded and local results

The graded rank obstruction, determinant reflection and cubic argument appeared in the December 13 manuscript [*Individual Betti numbers in codimension five*](https://doi.org/10.5281/zenodo.25141998). The local proofs and the mixed-degree certificate are included here in full.

- **Theorem 8.1** refines the exceptional graded format. At $p=3$ a failure requires characteristic two, $r_4\ge7$ and linear rank at most four for each row combination, even after field extension. At $p=4$ it requires $r_4\ge6$ and, outside characteristic two, $r_4\ge8$.
- **Theorems 8.2 and 8.3** give $\beta_2\ge\binom c2$ for Artinian almost complete intersections in regular local rings of dimension $c\ge 2$, including mixed characteristic, and $\beta_2\ge 10$ in five variables for every homogeneous Artinian cyclic quotient. One common generator degree and one common first-relation degree suffice at any generator count. This persists under small relative perturbations at fixed $p$. Duality yields the opposite bound, and pure resolutions satisfy all six bounds.
- **Theorem 8.4 and Corollary 8.5** give graded doubling, determinant reflection in rank four, and a lower bound of four on the rank of a bundle on projective four-space with isolated nonzero second intermediate cohomology. The formal table of length 7,652 fails doubling. The table of length 368 passes both graded tests. The two-generator theorem excludes it and every vector beginning $(2,7,9)$.
- **Theorem 8.6** gives the coefficientwise lower bound $[H^2_*(\bigwedge^2 E)]\succeq [W]+[D_3]$ at every width and in every characteristic. Here $E=\ker\widetilde d_2$, $K=\operatorname{im}d_1$, $W=\ker(\operatorname{Sym}^2K\to\operatorname{Sym}^2 F_0)$ and $D_i=\operatorname{im}(d_i\otimes M)$. At width five and middle rank four the exact length identity has four nonnegative terms in $P_0=\ell D_2+\ell I+\ell D_3+\ell\ker(C_0\to B_0)$, since $\ker\gamma=D_3$ after interchanging factors.
- **Theorem 8.7** concerns ungraded finite-length modules over $S_{\mathfrak m}$ with $p+5$ minimal relations. Put $L=\ell M$, $s=\ell\operatorname{Sym}^2 M$ and $a=\ell\bigwedge^2 M$. Multiplicative duality on a width-four cover $M=D/Rv$ gives a surjection $\operatorname{Sym}^3 V_e\twoheadrightarrow C_e^\vee$ for $V_e=vD/Rve$ and $C_e=\ker(e:Rv\to\operatorname{Sym}^2D)$. In every characteristic $s\le L$ at two rows, $s<7L/5$ and $a\le 3L/5$ at three rows, and $s<11L/6$ at four rows.
- The pencil of two rows computes $L-s$ as a splitting multiplicity. Further tests use cyclic quotients, overlapping column sets and nilpotence of the kernel of a cover. Appendix A proves the finite-length case of positive Boij-Soderberg decomposition.

## Building the manuscript

Build [main.tex](main.tex) with `tectonic main.tex`. The bibliography is included in the source.

## Standalone verification

Appendix B specifies the scope of each computation. All five programs use only the Python standard library and require Python 3.8 or later.

Run the [degree certificate and local examples](verify.py) from this directory.

~~~sh
OMP_NUM_THREADS=1 python3 -B verify.py
~~~

The finite step of Theorem 1.5 (§18.3) examines 910 pairs of row and linear-column counts. Eighteen pairs reach the multiset enumeration. The numbers of nine-shift lists at the successive stages are **1,566,423 → 619 → 359 → 0**. Of the 619 passing the pure inequalities, 260 have a negative upper layer and 359 violate reflection. Larger row counts are covered by (18.6).

The same program checks the numerical width exclusions, Koszul examples at widths five through seven, alternating matrices, staircase presentations and eight negative controls. The staircase examples meet the sufficient tensor-length inequality from (7.1). Both fail the strict entry-ideal test (7.2). The two signed comparisons share one Euler check and do not compute the section cokernel directly. The general local results are proved in the manuscript.

### Four companion programs

| Program | Scope | Named negative controls | Output bytes |
| --- | --- | ---: | ---: |
| [verify_codim5_core.py](verify_codim5_core.py) | 118-leaf certificate, convex hulls, pure diagrams, Koszul tables and bundle examples | 51 | 6,044 |
| [verify_common_degree_ext.py](verify_common_degree_ext.py) | Graded tests, moments, independent 37-leaf common-degree argument, Tor and presentation searches | 61 | 7,647 |
| [verify_p2_asymmetric.py](verify_p2_asymmetric.py) | 148 two- and three-row inputs, 36 detailed power and projection checks, 16 reconstructions, pencil and Koszul weight calculations | 74 | 2,488 |
| [verify_p3_cubic_duality.py](verify_p3_cubic_duality.py) | 60 covers, 628 omitted-column inputs (216 homogeneous inputs and 412 mixed-degree inputs), 20 detailed cases with 16 reconstructions, quartic evaluations and the linear exterior-length example | 91 | 1,039 |

The fourth companion program classifies columns by their term degrees before reduction in $D$. A separate check in §25.5 compares $Rv$ with the span of the homogeneous components of $v$ over $R$. Of the 412 mixed-degree inputs, 336 give a non-graded cyclic kernel $Rv$ in the given cover and 76 give a graded $Rv$. Those 76 include 29 with homogeneous image in $D$.

For three rows, write $\rho_j=\ell(v\mathsf S_{j-1}(D))$, $r=\ell(Rve_0)$ and $z=\ell(vD/(Rve_0+Rve_1))$, the final flag length. The fourth program checks $\rho_1=\rho_4$, $\rho_2=\rho_3$ and two numerical upper bounds on $\ell C_{e_0}$,

$$
\rho_1-r\le\ell\operatorname{Sym}^3(D/Re_0),\qquad
\rho_1-r\le\rho_2-r+2z.
$$

The first bound uses the cube of $D/Re_0$, which maps onto the cube of $V_{e_0}$. The program does not construct the trace, form $\operatorname{Sym}^3 V_{e_0}$ or compute the rank of (13.2). Proposition 13.2 proves multiplicative duality and Theorem 13.4 proves the cubic surjection.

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
