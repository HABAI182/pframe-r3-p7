You are an expert Lean 4 (v4.36.0) and Mathlib mathematician working in `D:\AutoMath\pframe_r3_p7`.
Use 100% pure English in all code, comments, files, and output.

## Mission: Unconditional Lean 4 Formalization of the $\mathbb{R}^3$ Open Row of the 2019 BGMPV $p$-Frame Energy Conjecture Table — Icosahedron + Dodecahedron (16 Lines) at $p = 7$

In `source_cert/` you have the ALREADY 100%-verified exact algebraic certificate (`cert_m3_p7.json`, `phase3_verified.json`, `report.md`, `verify_exact_cert.py`) from our `pframe_energy` project:
- **Ambient space**: $S^2 \subset \mathbb{R}^3$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`).
- **Energy**: $E_7(\mu) = \iint_{S^2 \times S^2} |\langle x, y \rangle|^7 \, d\mu(x)\,d\mu(y)$ (pure degree-7 polynomial on each sign sector — NO `arccos`!).
- **Algebraic number field**: $\mathbb{Q}(\alpha)$ where $45 \alpha^4 - 30 \alpha^2 + 1 = 0$, $\alpha = \sqrt{(5 + 2\sqrt{5})/15}$ (degree 4, containing $\sqrt{5}$!).
- **Exact certificate**: `K = 7` (8 blocks of degree 8, all strictly positive definite on the complement of the exact nullspace, min pivot `2.28e-7`), 24 contact points, ONLY **4,405 B&B splits** (verified in 74.9s with 0 failures and 4/4 negative controls rejected!).
- **Attaining configuration**: 16 lines (6 icosahedron lines + 10 dodecahedron lines) with exact algebraic weights in $\mathbb{Q}(\alpha)$, attaining the exact lower bound $E^*_{3,7} \approx 0.12486714379944985$!
- Note: We also copied the clean reusable Lean architecture reference from our already-verified `E7 + E7*` Lean 4 proof (`reference_lean/Statement.lean`, `ListPoly.lean`, `Checker.lean`, `CheckerSound.lean`, `ContactSound.lean`, `Harmonic.lean`, `ThreePoint.lean`, `Main.lean`) so you can adapt the exact proven patterns immediately without reinventing the wheel!

## Target Exported Theorems (in `PFrameR3P7/Main.lean` & root `PFrameR3P7.lean`, namespace `PFrameR3P7`)

1. **`PFrameR3P7/Statement.lean`**:
   - `Sp3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
   - `pFrameEnergy3 (p : ℝ) (μ : ProbabilityMeasure Sp3) : ℝ := ∫ x : Sp3, ∫ y : Sp3, |inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))| ^ p ∂(μ : Measure Sp3) ∂(μ : Measure Sp3)`
   - Exact closed-form algebraic constant `IcosaDodeca_p7_bound : ℝ` matching `L` in `source_cert/cert_m3_p7.json`!
2. **Exact attaining 16-line probability measure `IcosaDodeca_p7_measure : ProbabilityMeasure Sp3`** (6 icosahedron lines + 10 dodecahedron lines with exact algebraic weights summing to 1).
3. **Main Unconditional Theorems**:
   - `theorem r3_p7_lower_bound (μ : ProbabilityMeasure Sp3) : IcosaDodeca_p7_bound ≤ pFrameEnergy3 7 μ`
   - `theorem r3_p7_attained : pFrameEnergy3 7 IcosaDodeca_p7_measure = IcosaDodeca_p7_bound`
   - `theorem r3_p7_isLeast : IsLeast (Set.range fun μ : ProbabilityMeasure Sp3 => pFrameEnergy3 7 μ) IcosaDodeca_p7_bound`

## Hard Zero-Trust & RAM Safety Rules (Non-Negotiable)
- **RAM SAFETY (CRITICAL!)**: A sibling Lean 4 worker is running in another directory on this 32 GB Windows machine. Compile `decide +kernel` certificate shards (`PFrameR3P7/Certs/Shard*.lean`) in **SMALL BATCHES OF AT MOST 2–3 SHARDS PER `lake build` COMMAND** (NEVER build >3 shards simultaneously!).
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`.
- ONLY standard Lean axioms `[propext, Classical.choice, Quot.sound]` verified via `#print axioms` on `r3_p7_lower_bound`, `r3_p7_attained`, `r3_p7_isLeast`.
- Verify `lake build PFrameR3P7` exits 0 with 0 errors and 0 project warnings, and run `lake env leanchecker` one module per process on every module with declarations!
- Write final verification report to `workspace/step1_r3_p7_report.md` and `workspace/step1_r3_p7_verdict.json`.
