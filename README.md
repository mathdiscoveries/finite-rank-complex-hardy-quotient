# Norm-Attaining Operators from Complex $L^1(\mathbb{T})/H^1_0$ into Strictly Convex Spaces Have Rank at Most One (Lean 4)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization for **complex scalars only**. Let $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ with normalized Haar probability measure $m$, $H^1_0 = \{h \in L^1(\mathbb{T}) : \hat{h}(n) = 0 \text{ for all } n \le 0\}$, and $X = L^1(\mathbb{T})/H^1_0$ with quotient map $Q : L^1(\mathbb{T}) \to X$. This package proves all 11 compared theorems (all 11 flagged `is_main: true` in `ComplexHardyQuotient/fidelity.json` as Comparator targets, and grouped editorially in the companion paper as 6 main results—Theorem 1, Corollaries 2–4, Theorem 5, Proposition 6—and 5 supporting results—Proposition 7, Corollaries 8–10, Proposition 11):

- **Dual identification & explicit operator (`dual_isometry_HInfty_and_explicitOpT0`, paper Proposition 7):** $H^1_0$ is closed in $L^1(\mathbb{T})$, the bilinear pairing $\langle f, Q g\rangle = \int_{\mathbb{T}} f g\,dm$ identifies $X^*$ isometrically with $H^\infty$, and $T_0(Q g) = (\int g\,dm, \int z g\,dm)$ defines a bounded complex-linear operator $T_0 : X \to \ell_2^2(\mathbb{C})$.
- **Rank-one rigidity (`rank_eq_one_of_attainsNorm_extremePoint`, paper Theorem 1):** Every norm-one bounded complex-linear operator $T : X \to F$ attaining its norm at a unit vector $x \in X$ with $Tx$ an extreme point of $B_F$ has complex rank one.
- **Strictly convex consequences (`rank_le_one_of_mem_NA_strictConvex`, `not_mem_closure_NA_of_finite_rank_ge_two`, `not_dense_NA_strictConvex`, `not_hasPropertyB_strictConvex`, `not_hasPropertyB_piLp`, `not_hasPropertyB_euclideanTwo`, paper Corollaries 2–4 and 8–10):** For every strictly convex complex Banach space $F$ with $\dim_{\mathbb{C}} F \ge 2$ (including $\ell_p^n(\mathbb{C})$ for $1 < p < \infty$, $n \ge 2$, and $\ell_2^2(\mathbb{C})$), every operator in $\mathrm{NA}(X, F)$ has rank at most one, no finite-rank operator of rank $\ge 2$ lies in the operator-norm closure of $\mathrm{NA}(X, F)$, $\mathrm{NA}(X, F)$ is not dense in $L(X, F)$, and $F$ fails Lindenstrauss's property B.
- **Open sets of extreme points (`exists_rank_two_not_mem_closure_NA_of_open_extremePoints`, paper Theorem 5):** If $\dim_{\mathbb{C}} F \ge 2$ and the extreme points of $B_F$ contain a nonempty relatively open subset of $S_F$, then some rank-two operator in $L(X, F)$ lies outside $\overline{\mathrm{NA}(X, F)}$.
- **Exact norm and distance for $T_0$ (`norm_explicitOpT0`, `infDist_explicitOpT0_NA_eq_one`, paper Propositions 11 and 6):** $\|T_0\| = \sqrt{2}$ and $\operatorname{dist}(T_0, \mathrm{NA}(X, \ell_2^2(\mathbb{C}))) = 1$.

**Scope:** Complex scalars only. This formalization does **not** resolve the real-scalar finite-rank norm-attaining density question.

## Layout

- `Challenge.lean`: Standalone specification (13 definitions, 11 compared declarations with intentional Palomar Comparator `sorry` placeholders).
- `Solution.lean`: Proved re-export matching `Challenge.lean` and `comparator.json`.
- `comparator.json`: Palomar Comparator manifest listing all 11 compared theorem names and permitted axioms `{propext, Classical.choice, Quot.sound}`.
- `ComplexHardyQuotient.lean` & `ComplexHardyQuotient/`: 7 core proof modules (`Defs`, `Fejer`, `Dual`, `L1Attainment`, `Theorem1`, `Corollaries`, `Theorem3Prop4`), plus `Verify.lean` and `Sanity.lean`.
- Companion write-up and archive: <https://mathdiscoveries.org/results/finite-rank-complex-hardy-quotient>.
- `formalization.yaml`, `.zenodo.json`, `CITATION.cff`: Package metadata.

## Build & Verification

```bash
lake build Solution ComplexHardyQuotient
lake env lean ComplexHardyQuotient/Verify.lean
lake env lean ComplexHardyQuotient/Sanity.lean
```

`Solution.lean`, `ComplexHardyQuotient`, and all 115 explicitly listed theorems and lemmas in `ComplexHardyQuotient/Verify.lean` (the 11 compared theorems plus 104 supporting lemmas) compile with zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` holds 11 intentional Palomar Comparator `sorry` placeholders; Palomar Comparator verification is configured via `comparator.json` and `.github/workflows/palomar-preflight.yml`).

## Prior Work and Antecedents

The new operator results proved here (paper Theorems 1 and 5, Corollaries 2–4 and 8–10, and Propositions 6 and 11; not the classical dual identification $(L^1(\mathbb{T})/H^1_0)^* \cong H^\infty$ of Proposition 7) were not found in the searches logged across arXiv, Google Scholar, CORE, Hexagon, OEIS, and Stack Exchange (23 candidates: 16 relative, 7 irrelevant, 0 same-claim; unread or unreached sources remain: Acosta 1999 full text — abstract only, summarized via Acosta 2006 below — Ando 1978 full text via zbMATH metadata and Clouâtre–Davidson, Garnett 2007 textbook metadata, rate-limited Semantic Scholar and OpenAlex citation lists, MathSciNet, published journal versions of Lomonosov 2000/2001, and print-only monographs). Related prior work:

- Errett Bishop and R. R. Phelps, *A proof that every Banach space is subreflexive*, Bull. Amer. Math. Soc. 67 (1961), no. 1, 97–98 (`doi:10.1090/S0002-9904-1961-10514-4`).
- Joram Lindenstrauss, *On operators which attain their norm*, Israel J. Math. 1 (1963), no. 3, 139–148 (`doi:10.1007/BF02759700`).
- Jean Bourgain, *On dentability and the Bishop-Phelps property*, Israel J. Math. 28 (1977), no. 4, 265–271 (`doi:10.1007/BF02760634`).
- Tsuyoshi Ando, *On the predual of $H^\infty$*, Commentat. Math., Spec. Vol. I (1978), 33–40 (`Zbl 0384.46035`; zbMATH metadata and secondary attribution via Clouâtre–Davidson 2015 below).
- María D. Acosta, *Denseness of norm-attaining operators into strictly convex spaces*, Proc. Roy. Soc. Edinburgh Sect. A 129 (1999), no. 6, 1107–1114 (`doi:10.1017/S0308210500019296`; abstract read, summarized via Acosta 2006 below).
- Victor Lomonosov, *A counterexample to the Bishop-Phelps Theorem in complex spaces*, Israel J. Math. 115 (2000), 25–28 (`doi:10.1007/BF02810578`; author preprint dated August 30, 1998 read in full).
- Victor Lomonosov, *The Bishop-Phelps Theorem Fails for Uniform Non-selfadjoint Dual Operator Algebras*, J. Funct. Anal. 185 (2001), 214–219 (`doi:10.1006/jfan.2001.3754`; author manuscript read in full).
- María D. Acosta, *Denseness of norm attaining mappings*, RACSAM 100 (2006), 9–30 (<https://www.rac.es/ficheros/doc/00231.pdf>); summarizes Acosta's 1999 infinite-dimensional strictly convex / $C$-rotund result as Theorem 28 and lists property B for finite-dimensional spaces as open.
- John B. Garnett, *Bounded Analytic Functions*, Graduate Texts in Mathematics, Springer (2007) (`doi:10.1007/0-387-49763-3`; metadata read — classical Hardy-space background).
- Gilles Godefroy, *A survey on Lipschitz-free Banach spaces*, Comment. Math. 55 (2015), no. 2, 89–118 (`doi:10.14708/cm.v55i2.1104`, <https://bibliotekanauki.pl/articles/746348.pdf>).
- Raphaël Clouâtre and Kenneth R. Davidson, *The unit ball of the predual of $H^\infty(\mathbb{B}_d)$ has no extreme points*, Proc. Amer. Math. Soc. 144 (2015), no. 4, 1575–1580 (`doi:10.1090/proc/12964`, `arXiv:1504.01016`).
- Miguel Martín, *The version for compact operators of Lindenstrauss properties A and B*, Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas 110 (2016), 269–284 (`doi:10.1007/s13398-015-0219-5`, `arXiv:1502.07084`).
- Vladimir Kadets, Ginés López, and Miguel Martín, *Some geometric properties of Read's space* (`arXiv:1704.00791`; abstract read — functionals on Read's space).
- Vladimir Kadets, Ginés López Pérez, Miguel Martín, and Dirk Werner, *Equivalent norms with an extremely nonlineable set of norm attaining functionals* (`arXiv:1709.01756`; abstract read — norm-attaining functionals).
- Vladimir Kadets, Ginés López, Miguel Martín, and Dirk Werner, *Norm attaining operators of finite rank*, in *The Mathematical Legacy of Victor Lomonosov*, De Gruyter (2020), 157–188 (`doi:10.1515/9783110656756-013`, `arXiv:1905.08272`).
- Sheldon Dantas, Mingu Jung, Óscar Roldán, and Abraham Rueda Zoca, *Norm-attaining tensors and nuclear operators* (`arXiv:2006.09871`).
- Leonid Golinskii and Vladimir Kadets, *Modulus support functionals, Rajchman measures and peak functions*, Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas 115 (2021), 52 (`doi:10.1007/s13398-020-00974-5`, `arXiv:2008.00845`).
- Audrey Fovelle, *Norm attaining operators into locally asymptotically midpoint uniformly convex Banach spaces* (`arXiv:2402.19067`; abstract read — infinite-dimensional targets with normalized basic sequences).
- Miguel Martín, *A Banach space whose set of norm-attaining functionals is algebraically trivial*, J. Funct. Anal. 288 (2025), 110815 (`doi:10.1016/j.jfa.2024.110815`, `arXiv:2406.07273`).
- Sheldon Dantas and Helena del Río, *On the Bollobás theorem for complex $C(K)$-spaces* (`arXiv:2607.22228`; abstract read — positive Bollobás density on complex $C(K)$ spaces).
- Manwook Han, Sun Kwang Kim, Miguel Martín, and Abraham Rueda Zoca, *Projective norm-attainments and their implications* (`arXiv:2607.28054`; abstract read — tensor/bilinear attainment on $L^1(\mathbb{T}) \to \ell_2^2$).
- Manwook Han, Miguel Martín, and Daniel L. Rodríguez-Vidanes, *Norm-attaining operators on renormings of $c_0$* (`arXiv:2611.28352`).

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
