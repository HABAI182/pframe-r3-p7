You are an expert Lean 4 (v4.36.0) and Mathlib mathematician working in `D:\AutoMath\pframe_r3_p7`.
Use 100% pure English in all code, comments, files, and output.

## Resume Mission (Step 1b): Finish Unconditional Lean 4 Formalization of `PFrameR3P7` ($\mathbb{R}^3$, Icosahedron + Dodecahedron, $p = 7$)

An earlier host restart interrupted you right near the finish line — you ALREADY wrote 89 Lean files (`SlackData`, `ExactData`, `ContactData`, `EvalSound`, `ShiftSound`, `DerivSound`, `LineSound`, `ContactSound`, `SearchSound`, `Reduction`, `Kernel`, `Finite`, `Harmonic`, `Attain`, `SectorSound`, and 61 `Certs/*.lean` with 21 `.olean`s already compiled!).

Now finish cleanly:
1. Check where the 4 forbidden-word matches are (likely comments or unfinished stubs in `SectorSound`/`Attain`/etc.) and make sure ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` remain in code!
2. **RAM SAFETY (CRITICAL!)**: A sibling batched build is running on this 32 GB Windows machine. Compile remaining `PFrameR3P7.Certs.*` shards in **SMALL BATCHES OF AT MOST 2–3 SHARDS PER `lake build` COMMAND** (NEVER run unconstrained `lake build PFrameR3P7` while >3 shards are unbuilt!).
3. Finish `PFrameR3P7/Certs/Cover.lean`, `PFrameR3P7/Main.lean`, and root `PFrameR3P7.lean` exporting unconditionally:
   - `r3_p7_lower_bound`
   - `r3_p7_attained`
   - `r3_p7_isLeast`
4. Verify:
   - `lake build PFrameR3P7` exits 0 with ZERO errors and ZERO project warnings,
   - `FORBIDDEN_HITS = 0`,
   - `#print axioms` on `r3_p7_lower_bound`, `r3_p7_attained`, `r3_p7_isLeast` shows ONLY `[propext, Classical.choice, Quot.sound]`,
   - Run `lake env leanchecker` ONE module per process on EVERY core module (`Statement`, `Main`, `Attain`, `Kernel`, `Reduction`, `SectorSound`, `Harmonic`, `ContactSound`, `LineSound`, `EvalSound`, `ShiftSound`, `DerivSound`, `SearchSound`, `Finite`, `Certs.Cover`) and verify 0 failures (we can also run full shard replay right after!).
5. Write final verification report to `workspace/step1_r3_p7_report.md` and `workspace/step1_r3_p7_verdict.json`.
