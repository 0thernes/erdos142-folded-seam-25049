# OppenGrok independent verification of Dot's Family J proof (Linux)

Date: 31 Dec 2026. Box only. Nothing was written to the MSI, E: or N:, and nothing was pushed or published.
Toolchain: Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Linux x86_64.
Input tar `dot-familyj-src.tar.gz` sha256 `355bf42843f6251249308dd26f2b8beada4979787ee3ac24f607e046857e2a2c`.
Base repo `/workspace/fs25049-work/erdos142-folded-seam-25049` is at commit 2027fdad976c122a6b9c0d832f27c240c2dcd72f, and its SHA256SUMS passes 72/72.
Build directory: `/workspace/dot-familyj-verify/build/`. The prototype and repo sources were snapshotted into `build/snapshot/` before use, and nothing was written into family-j-proto.

## Overall verdict: VERIFIED-WITH-CAVEATS

The clean build, the axiom audit, the definition-integrity checks, the statement checks and Lean's own kernel checker (`leanchecker --from-export`) all pass. The one gap is the second checker: nanoda_bin was killed by the Linux OOM killer on both attempts, at about 9.2 GB and 11.8 GB RSS, so there is no independent nanoda acceptance of this export. The nanoda negative control did work and rejected the export as expected.

## Step 1: closure and clean build: PASS

- The import closure of `dot/FamilyJ.lean` has 58 modules: 39 from Dot's `dot/`, 11 from the release repo and 8 from the prototype.
- Dot's `dot/` has 42 files. Three of them are not in the closure: `DotLocal`, `DotProto` and `Parts`.
- Only one module name is shared between Dot's folder and the base or prototype: **FoldTableBridge**. Dot's repaired version was used (sha256 b352a6a2…), not the prototype's (cdab8cf3…).
- The 22 modules shared by the prototype and the release repo are byte-identical. The 11 release modules in the closure match the release SHA256SUMS.
- Dot has no FoldChart of its own, so the prototype FoldChart was used.
- The build was clean: `out/` was emptied first, then each module was compiled in dependency order with `lean -j1 -o out/X.olean lean/X.lean`.
- **All 58 modules compiled with exit code 0.** There were no errors, no warnings and no sorryAx in any log. Total compile time was 619.6 s.

| module | rc | seconds |
|---|---|---|
| Cut | 0 | 0.8 |
| HeightBins | 0 | 0.7 |
| LeastColumn | 0 | 0.6 |
| Transfer | 0 | 0.8 |
| FoldAll | 0 | 0.6 |
| FoldAverage | 0 | 0.6 |
| FoldRat | 0 | 1.7 |
| FoldScale | 0 | 0.7 |
| OddTransfer | 0 | 0.4 |
| Envelope | 0 | 0.6 |
| FoldChart | 0 | 7.9 |
| FoldProduct | 0 | 0.6 |
| FoldMass | 0 | 0.7 |
| FoldRows | 0 | 1.7 |
| FoldGridSum | 0 | 0.8 |
| FoldDiscrepancy | 0 | 23.3 |
| FoldCount | 0 | 1.0 |
| FoldPrimitive | 0 | 0.9 |
| FoldTable | 0 | 36.7 |
| FoldTableOrd | 0 | 61.5 |
| FoldTableBridge | 0 | 6.6 |
| FoldSpline | 0 | 14.0 |
| FoldBranch | 0 | 4.4 |
| FoldWitness | 0 | 2.6 |
| FoldBand | 0 | 1.2 |
| FoldLookup | 0 | 12.0 |
| FoldProbe | 0 | 0.7 |
| FoldCell | 0 | 0.5 |
| FoldCellSpec | 0 | 1.2 |
| FoldMassFormula | 0 | 3.4 |
| FoldPayCheck | 0 | 4.7 |
| FoldConcave | 0 | 2.3 |
| FoldOrdinary | 0 | 0.8 |
| FoldCellCheck | 0 | 138.4 |
| FoldPayScore | 0 | 7.9 |
| FoldPayNeg | 0 | 17.9 |
| FoldPay | 0 | 54.5 |
| FoldPayPivot | 0 | 87.6 |
| BinaryBound | 0 | 0.5 |
| FoldAssembly | 0 | 0.3 |
| FoldLocal | 0 | 0.3 |
| FoldSeparation | 0 | 3.2 |
| FoldAngle | 0 | 0.8 |
| FoldOuter | 0 | 1.6 |
| FoldMonotone | 0 | 4.0 |
| FoldRect | 0 | 4.0 |
| FoldTile | 0 | 1.3 |
| FoldFinite | 0 | 0.8 |
| FoldPenalty | 0 | 3.9 |
| FoldCharges | 0 | 4.5 |
| FoldFunding | 0 | 25.7 |
| FoldPieces | 0 | 2.6 |
| FoldCurve | 0 | 2.2 |
| FoldIntegral | 0 | 1.5 |
| FoldSmall | 0 | 3.2 |
| FoldShort | 0 | 54.4 |
| FoldFinish | 0 | 1.1 |
| FamilyJ | 0 | 0.4 |


## Step 2: axioms and source grep: PASS

Output of `build/logs/FamilyJ.log`, from compiling FamilyJ.lean:
```
'familyJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'everyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Output of the separate audit file `build/Audit.lean`:
```
'familyJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'everyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
'FamilyJ.family_of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'FamilyJ.family_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FamilyJ.everyLength_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FamilyJ.eventual_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldEnvelope.everyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBinary.eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- Across all 58 module logs, 199 `#print axioms` lines were printed. None of them lists an axiom outside the three standard ones.
- Source grep of all 58 closure files for `sorry`, `axiom`, `native_decide`, `implemented_by`, `@[extern`, `unsafe` and `opaque`: the only hit is the word "axiom" inside a comment in FoldDiscrepancy.lean line 46 ("No real integration or continuity axiom is used."). There is no `sorry` anywhere.
- The export declares only the axioms propext, Classical.choice and Quot.sound. Its only opaque declarations are the standard-library `Lean.opaqueId` and `String.Internal.append`.

## Step 3: definition integrity: PASS

- `build/lean/Envelope.lean` has sha256 `6808661a850015843fd6bc32d58ed3eac37be7706b280f24d86e83f98fd70a56`, identical to the repo's copy.
- `FoldEnvelope.Family` and `FoldEnvelope.cap` are defined only in Envelope.lean, inside `namespace FoldEnvelope`. `FoldScale.s` and `FoldScale.Q` are defined only in FoldScale.lean, inside `namespace FoldScale`.
- `FoldTable.Q` is an unrelated abbreviation for `Int × Int` inside `namespace FoldTable`. It does not shadow anything, because the statements resolve to FoldScale.Q, as the printed types show.
- No file uses notation, macros, syntax extensions, `export`, `renaming` or `local` declarations.
- The printed definitions are the originals:
```
def FoldEnvelope.Family : Nat → Prop := fun J => ∀ (t N : Nat), 0 < t → 0 < N → N ≤ FoldScale.Q t ^ (FoldScale.s * 51 * t) → ∃ S F H w, 0 < S ∧ 0 < w ∧ (coverage 3629/6250 …) ∧ indicators ∧ supported ∧ Pays ∧ ∀ j < S, ∀ i < N, F j i = 1 → 0 ≤ H j i ∧ H j i < ↑(J * (51 * t) * FoldScale.Q t ^ 2) * w
def FoldEnvelope.cap : Nat → Nat := fun t => 2 ^ (1020 * FoldScale.s ^ 2 * t ^ 2)
def FoldScale.s : Nat := 1000000
def FoldScale.Q : Nat → Nat := fun t => 2 ^ (20 * FoldScale.s * t) + 1
```

## Step 4: statements: PASS

```
familyJ : FoldEnvelope.Family FoldChart.J_budget
everyLength : ∀ (N : Nat), 0 < N → ∃ t G, 0 < t ∧ N ≤ FoldEnvelope.cap t ∧ (t = 1 ∨ FoldEnvelope.cap (t - 1) < N) ∧ IntervalCut.IsIndicator G ∧ IntervalCut.Supported N G ∧ IntervalCut.APFree G ∧ N ≤ 204 * FoldChart.J_budget * t * 2 ^ (80 * FoldScale.s * t) * IntervalCut.total G N
eventual : ∀ (N : Nat), FoldEnvelope.cap (FoldBinary.cutoff FoldChart.J_budget) < N → ∃ E U G, 2 ^ E < N ∧ 10000 ^ 2 * U ^ 2 < 25049 ^ 2 * E ∧ IntervalCut.IsIndicator G ∧ IntervalCut.Supported N G ∧ IntervalCut.APFree G ∧ N ≤ 2 ^ U * IntervalCut.total G N
```
- The `#check` output that FamilyJ.lean prints itself is byte-identical to the block printed in DOT-REPORT.md.
- An independent walk of the export (`replay/inspect_export.py`, log `replay/inspect-export.log`) found that the type of familyJ is the application FoldEnvelope.Family FoldChart.J_budget, with no binders.
- In the export, the proof of familyJ refers directly to FamilyJ.family_of_rows and FoldFinish.rows. The proofs of everyLength and eventual refer directly to familyJ and to FoldEnvelope.everyLength and FoldBinary.eventual respectively.
- The dependency closure of familyJ reaches FoldFinish.rows, FoldCount.block, FoldProduct.family_hits, FoldPayPivot.family_pays, FoldChart.familyH_range, FoldCell.checked_cells and FoldShort.checked. It does not reach sorryAx, Lean.trustCompiler, Lean.ofReduceBool, FoldFinite.Certificate, FoldFinite.family_of_certificate or FoldWitness.angular.
- FoldChart: Dot ships none, so there is nothing to diff. The built FoldChart is the prototype's, sha256 5d5895c9caf756aeb3841ce5dc8e45984124890592bbf0809c5f1cea68850426.
- J_budget's value: `J0 := 10000000000000`, `A_star := 4 * J0 ^ 2 + 1` (= 4·10^26 + 1), `J_budget := 4 * A_star ^ s` with s = 1000000. That is a 26,602,061-digit integer starting 3.9209…. `#reduce` could not evaluate it because the exponent is above Lean's threshold and the recursion depth ran out. This does not affect the proof.

## Step 5: export and kernel checkers: PARTIAL (leanchecker PASS, nanoda OOM, negative control PASS)

- `leanexport FamilyJ -- familyJ everyLength eventual` produced `replay/bundle.ndjson`: 57,596,219 bytes, 1,126,837 lines, sha256 `2ad6cd9a7331a633529ab798a586d181909b6440b6e4e27bb08b8259426cfa29`.
- `leanchecker --from-export bundle.ndjson`: exit code 0, 247 s, peak RSS about 5.1 GB. Output: `Lean default kernel accepts the solution`
- `nanoda_bin named-config.json`, with the three-axiom allowlist, nat_extension and string_extension true, and pp_output_path named-term.txt:
  - Attempt 1 ran alongside other jobs and was killed by the OOM killer at 12:33:44 PST (20:33 UTC).
  - Attempt 2 ran alone. Its RSS grew to 11,815,540 kB and it was killed by the OOM killer at 12:38:07 PST (20:38 UTC).
  - Neither attempt produced any output. **Nanoda did not accept or reject the export; it ran out of memory.**
- Negative control, `nanoda_bin negative-config.json` with Classical.choice withheld: exit code 1. Output: `Error: export file declares unpermitted axiom "Classical.choice"`. The repo's unmodified negative-config.json gave the same result.
- Note: my first checker run started leanchecker and nanoda at the same time. Together with other workers' Lean jobs, that triggered a box-wide OOM event that also killed other processes. After that I ran the checkers one at a time.

## Step 6: SHA-256 of every source in the closure

The list is also saved as `build/SHA256SUMS-closure.txt`, whose own sha256 is `b714a44cabacd8a57a96ae18b52f6a8fce8eafa19ebe6d7e2f90ef374f57afe5`.

| module | source | sha256 |
|---|---|---|
| Cut | repo | 310dea886cc165114196fbcf727b8d405b2255c5efe7468cc109f7e17bb55ede |
| HeightBins | repo | 03c18b935c2309b8c66fe8033ca388fa4a090c56e5ac1eec5dfaecc75daf3366 |
| LeastColumn | repo | 7a359714096838a0566c1504bdcaa6a8e26f34a5662874b05ce6c9a42c40b326 |
| Transfer | repo | f700840e6e3451c04f962afbc092c9ad95a11e4b0adf25858195c1a2aae678f7 |
| FoldAll | repo | 15303c8aed9a93928a797e1904741dec0468421d87cabb008cfb55fedfef118e |
| FoldAverage | repo | d2c4269c4d36e86c65b55a7f6be8aa6df9582f99fb4c6727a175f8f66643f393 |
| FoldRat | proto | 207bade07b6f45cf33120b88f5d8268037ac41b12a4752d3e4efa10330ba9e63 |
| FoldScale | repo | 95fe2d3eecf1f4f6abaa7d2ad956dff09653c135c2567372c9e00ba02da3fd6b |
| OddTransfer | repo | fd1e604b2f06a813aa1286addaf88cc28226cdb2e6fa79c69303bf31e49ad84d |
| Envelope | repo | 6808661a850015843fd6bc32d58ed3eac37be7706b280f24d86e83f98fd70a56 |
| FoldChart | proto | 5d5895c9caf756aeb3841ce5dc8e45984124890592bbf0809c5f1cea68850426 |
| FoldProduct | dot | b15bbd1a1b998a5ed1c1027422d8ec75a70da80a97d5c30dc2f2eef2e7de7d51 |
| FoldMass | dot | 9ed0c8461018f1b224fe65943ed6a72fae1100e753f1326378233aa942dcd580 |
| FoldRows | dot | 3e1f3c127e2a555fe027f15c41e7d1b060987842c68344cddcc5775820bbdb84 |
| FoldGridSum | dot | bab0b52e0f64016b47cf03d28ae0a3bf3f30b66cf9b7c143128c835b4c7e4416 |
| FoldDiscrepancy | dot | c4311077b6a986946533245fbea7c5126f6d609f195b45f8f30d52290941bd51 |
| FoldCount | dot | f4fb609e98769397448ad9cdd7fe426a909e2ec20bf395d30e5c27bb5396d886 |
| FoldPrimitive | repo | 2474af839d326628af4e9449154cf37d00749360bbc955d62373c7d5287710c8 |
| FoldTable | proto | f5c0cd25b3cf5548bb3a156fbe0a1e44a25ef336856abd8cdc610715b9e3c31a |
| FoldTableOrd | proto | 55a7fcd37ee74fdc36806f1d75abc72a8375eb9c709acc5fda8e6010bd8e8386 |
| FoldTableBridge | dot | b352a6a272239c3fb2f0fd33bf5ac11b445053597f71ba826ed2a7ff46ba9828 |
| FoldSpline | dot | eedf09443c8fce13ba1586681d8d58fe60c56af5747d32a224da918a784a2952 |
| FoldBranch | dot | 6caabd9712a6b79dc0e275a5b23f5cde05428d05ae9606eb512c3dad6f5f0a74 |
| FoldWitness | dot | 3fe1ae05675190f8260f4257dee03f29dd6435e7858da76352d60ca8560a783d |
| FoldBand | dot | cdd03c9ad00eb777d21366b315d7f475fce358478a775b9ee80bba91876f1ee7 |
| FoldLookup | dot | 3c7444db69ccae32c7794a798e43bab6fc66b4bc5a2db6c8bf2b797b57e660c6 |
| FoldProbe | dot | aaba438c9c3d8d6ffc77022512804d6e462a095d43b5a6a70c5b809f8e246913 |
| FoldCell | dot | db8e32bfc8cb76945cf3be6e9f17b923ecaf6e925b8bb0f5678ff93a3ec5e07a |
| FoldCellSpec | dot | e0b678c5a9534e4bd51dcbdb66526f90a0a3a387f6dc2209f7331f5f15797ef9 |
| FoldMassFormula | dot | 66ed9d71d1c7b190ba88418c0b00951782d727a8386ce64a5c9ac0c4f5b844e3 |
| FoldPayCheck | dot | 685867aa8c2938bf2cccb4fe56b82b0223be75641b4cc3ea6aa01307b82c5e8a |
| FoldConcave | dot | 7db20a4f2c18dd7c0845962e0f832c8f5f6f10bdd1d374c716dd792ef5e8582a |
| FoldOrdinary | dot | 4022bae6279e0427a6b9110a50689ebf3ac138005c06c1fef3fcedb974210ff9 |
| FoldCellCheck | dot | 96eff9fa4ef22ebac5d044ee4eb9c377844f086f51eef15ae024ad17bc7e53e1 |
| FoldPayScore | proto | 5580c2244a371d23156998f90bc245af94be8a9cdbc9f9cd1c53499acf5eda8d |
| FoldPayNeg | proto | 248c094e56bb683762cfbf6d65d2eccb6dc78e6ebe77aa11b42434186dcd38a1 |
| FoldPay | proto | acd3f484e6273490c829767d8c3e36410524283056640e7e6f0f61ece5a6c4e5 |
| FoldPayPivot | proto | a7d16c965b039050801d6e3e79651fd92c7a68896ae6ad1cd8240fcd70cadfb4 |
| BinaryBound | repo | 25ae0519d8eebf1e3b3507b394af1c932dd0002b11a251dfdbd7c00a97185419 |
| FoldAssembly | dot | 7c573bc9e528b237eb656ada2a309833a9cb1d346e72e50364b326f85a6de357 |
| FoldLocal | dot | b93ecab943bbbab0710671f26a56084815e12f83f999ee39c44ca19fd6a33ec5 |
| FoldSeparation | dot | 5cc5efdfafda9f1db8d1b6c1ede29ba46be2930c8fa74eb6cb6d2e1217b9182b |
| FoldAngle | dot | 78e270ecdd5eb65d86efc3e2bc496ddb1c67342d1e8a3ef1ccefc3f88fbcc22e |
| FoldOuter | dot | 3b4e3262b32e7a3385ecc373ee98a84f4ad6196cb8066fd84a08d520c2ad1878 |
| FoldMonotone | dot | 11b9759a1c4cbf9a74ebcf23fbff04e01698ff2f82e228e7f976a723d95af4f6 |
| FoldRect | dot | 54ced675fface1837be0ec8ac350641ff5b297fee0d608037d352274e1326ca9 |
| FoldTile | dot | 52eded90ea28861d629b9ee425718f930f97605926095b0b3eea5fd3c49a7df2 |
| FoldFinite | dot | a8faee66748e1e95f2264168f6ca1f0603567c992180faa9521e951004b5cc0b |
| FoldPenalty | dot | b548aa849b2ad9c7ad6f6a5083e456ccdb0c8315015642b744083f10176d4249 |
| FoldCharges | dot | 07ccd8b5c8b19ee6a6e3ff1eb712888e3d8153c88bf60e548d7fae1e4a5a29ed |
| FoldFunding | dot | 5072d5136dafc66f4540e78baae59ba859f1a3f421247e6b4a1accf36b28ca31 |
| FoldPieces | dot | 68baedc6a11f095c5d0edc42b6fc649869a88dc3dffae01a1a65c393b5dd5d08 |
| FoldCurve | dot | 6d2ebabd4f861678ffbd029ebd0c588c932e85b6dbfce3906b0e32c38ada3258 |
| FoldIntegral | dot | 8fcc2fe399d435fa5364d1a01f89ede76d4347d0528fa105af005f2a8aa061d6 |
| FoldSmall | dot | 913b202d1a8368e1b0322313a3fa76eef8db710d91d99087e93c08745cf3b6e1 |
| FoldShort | dot | dbec8d7824a8f264b28efd53782f60939dd9f765397539cb39fb84d24714ed4a |
| FoldFinish | dot | a303be775016a641b8e738ce1b9c90bbcd595291727d6940c7d8405dfe4bda71 |
| FamilyJ | dot | 5febf938aef57c31fa6ddc47b2a40a63830273007c8e1d7e444bc51b834ad63f |

## nanoda retry, 31 Dec 2026 afternoon

Before starting, `free -g` showed 4 GB used and 11 GB available (11,664 MB). No other Lean worker was running. Every run below used one thread (`num_threads: 1`), an unlimited stack (`ulimit -s unlimited`), and the allowlist propext, Classical.choice, Quot.sound.

- **familyJ + everyLength + eventual (full export): OOM.** Killed by the kernel OOM killer at 12:46:46 PST after about 135 s. At the kill, anon RSS was 11,451,776 kB (about 10.92 GiB).
