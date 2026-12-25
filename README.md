# Formal Verification of the 7-Frame Energy Bound on S^2 (Icosahedron + Dodecahedron)

Lean 4 formalization of the sharp lower bound for the $7$-frame energy on the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ and its attainment by the $16$ lines through the vertices of a regular icosahedron ($6$ lines) and the dual dodecahedron ($10$ lines), with exact weights in $\mathbb{Q}(\alpha)$ where $45\alpha^4 - 30\alpha^2 + 1 = 0$.

This repository is a companion to the manuscript and umbrella repository:

- **Preprint & primary Lean 4 repository (`E_7 + E_7*`, `E_6 + E_6*`)**: [HABAI182/pframe-energy](https://github.com/HABAI182/pframe-energy)
- **Full-interval outward-rounded verifiers (`(4, 6)` and `(6, 8)`)**: [HABAI182/pframe-intervals](https://github.com/HABAI182/pframe-intervals)

## Main Formal Theorems

| Theorem | File | Statement |
|---|---|---|
| `PFrameR3P7.r3_p7_lower_bound` | `PFrameR3P7/Main.lean` | `IcosaDodeca_p7_bound ≤ pFrameEnergy3 7 μ` for all Borel probability measures `μ` on `S²` |
| `PFrameR3P7.r3_p7_attained` | `PFrameR3P7/Main.lean` | `pFrameEnergy3 7 IcosaDodeca_p7_measure = IcosaDodeca_p7_bound` |
| `PFrameR3P7.r3_p7_isLeast` | `PFrameR3P7/Main.lean` | `IsLeast (Set.range (pFrameEnergy3 7)) IcosaDodeca_p7_bound` |
| `PFrameR3P7.IcosaDodeca_p7_measure_eq_sum` | `PFrameR3P7/Export.lean` | Explicit Dirac point-mass expansion over the 6 + 10 lines |
| `PFrameR3P7.lines_distinct` | `PFrameR3P7/Attain.lean` | The 16 unit vectors span pairwise distinct lines |

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- **Size**: 88 Lean files (21,435 lines, including 40 kernel-checked certificate shards)
- **Hygiene**: Zero `sorry`, zero `native_decide`; `#print axioms` confirms only `[propext, Classical.choice, Quot.sound]`
- **Statement digest (`PFrameR3P7/Statement.lean`)**:
  `120cba3b0ccd561a0510f29417919f89293d20210ef1cc7a248e6d81a65ffd19`

## Building & Checking

```bash
lake build PFrameR3P7.Export
lake env leanchecker PFrameR3P7.Main
lake env leanchecker PFrameR3P7.Export
```

## Author & License

Bailian He, Zhejiang University (`hebailian@zju.edu.cn`, ORCID [0009-0001-2804-6161](https://orcid.org/0009-0001-2804-6161)).
Released under the MIT License (`LICENSE`).
