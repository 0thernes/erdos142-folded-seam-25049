# Dot independent rerun of Family J

31 December 2026 · Local Windows build · Prepared for Alex

## Verdict

**The discrete family is proved for the original definition.** [FamilyJ.lean](dot/FamilyJ.lean) proves `familyJ : FoldEnvelope.Family FoldChart.J_budget`, then specializes the two release theorems. `everyLength` requires only a positive length. `eventual` requires only the stated lower threshold on the length. Neither theorem takes a family, grid estimate, table property, or experimental certificate as an input.

**Kernel verification passed.** Lean accepted the three-target and 120-target exports and the explicit module replay. The fresh replay passed as well. This is an interim report while the additional checks finish. The full Nanoda cross-check was limited by memory.

**The mathematical claim remains the upper bound \(C_{4c}\le 2.5049\).** The kernel endpoint is an exact integer statement. For \(N>\mathrm{cap}(204J+80s+3)\), it gives an indicator of a progression-free set \(G\subset[0,N)\) and natural numbers \(E,U\) with

\[
  2^E<N,\qquad 10000^2 U^2<25049^2 E,\qquad N\le 2^U |G|.
\]

The elementary real comparison \(U<2.5049\sqrt{\log_2 N}\) follows by monotonicity of the logarithm, square root and exponential. That last comparison is written mathematics outside this Lean development. Translating the set by one gives the customary interval \([1,N]\). There is no lower bound on \(C_{4c}\), equality, optimality, solution of Erdős #142, publication, priority finding, or peer review implied by this rerun.

I independently [walked the exported expressions](logs/inspect-export.log). The type node for `familyJ` is a direct application of `FoldEnvelope.Family` to `FoldChart.J_budget`, with no binder. The terms of both consequences reference `familyJ` and the corresponding base theorem. The dependency walk reaches the actual payment, height, ordinary cell, angular, block and product proofs. It finds no use of `FoldFinite.Certificate`, its conditional family theorem, or the 2,048-entry angular witness. The shape check in [inspect_export.py](inspect_export.py) complements the kernel replays.

The three final declarations and their axiom output follow verbatim from [the compiler](logs/FamilyJ.log).

```text
familyJ : FoldEnvelope.Family J_budget
everyLength (N : Nat) (hn : 0 < N) :
  ∃ t G,
    0 < t ∧
      N ≤ FoldEnvelope.cap t ∧
        (t = 1 ∨ FoldEnvelope.cap (t - 1) < N) ∧
          IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 204 * J_budget * t * 2 ^ (80 * s * t) * total G N
eventual (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget) < N) :
  ∃ E U G,
    2 ^ E < N ∧ 10000 ^ 2 * U ^ 2 < 25049 ^ 2 * E ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2 ^ U * total G N
'familyJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'everyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What I verified

### Input identity and environment

- The supplied `familyj-pack.tar.gz` has SHA-256 `1a74ae3390cb9015ef9f2627cb49b8d86dfd15d63ca04e4ac9efcb828db1028f`. I re-read all **120** regular archive members and compared their bytes with the input trees. All matched. The 22 shared Lean modules in the prototype equal the 22 base sources byte for byte.
- The supplied `SHA256SUMS` has **72 entries**. All **72/72** passed. The brief expected 70. There are no unmatched entries or ignored hashes. The evidence is in [archive.log](logs/archive.log), [manifest.log](logs/manifest.log) and [the end-of-run checks](logs/evidence.log).
- The brief identifies `v1.0.2` at `2027fdad976c122a6b9c0d832f27c240c2dcd72f`. The packed README and STATEMENT identify `v1.0.1` and codemeta identifies `1.0.0`. The pack has no Git history. The hashes identify the tested payload unambiguously. I cannot independently attest its Git commit or tag from that payload. All three PDF digests match the package statement. I audited the supplied LaTeX.
- I installed the locally available Windows Lean distribution under [toolchain](toolchain) and used the executable directly. [Version output](logs/version.log) gives Lean 4.35.0, `x86_64-w64-windows-gnu`, release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The Windows binaries differ from the Linux distribution named in the release metadata. No Mathlib or external Lean package is involved. [Tool hashes](logs/tools.log) cover Lean, leanexport, leanchecker and Windows Nanoda. The Python interpreter was 3.12.10.
- Working directories, compiler outputs, caches, temporary paths, retained controls and evidence were confined to this E workspace. The [environment script](env.ps1) records the redirects. Existing tools outside it were read as inputs. The lowest recorded free-space sample at command completion was **38.596 GiB**. No other workspace was used for outputs, no intake was attempted and nothing was published or sent.

### Base release and exact arithmetic

| Check | Observed result |
|---|---|
| Base sources | 22 compiled, including the checks, `Envelope` and `BinaryBound` |
| [Main export](replay/main/export.log) | 116 named proofs, 3,832 declarations accepted by unmodified Windows Nanoda |
| [Binary export](replay/binary/export.log) | 5 named proofs, 2,103 declarations accepted by unmodified Windows Nanoda |
| Lean kernel | Both sets passed `leanchecker --from-export`, explicit module replay and `--fresh` |
| Negative proof controls | Both Nanoda runs with `Classical.choice` withheld exited 1 for the expected unpermitted axiom |
| Axioms | All 121 supplied axiom lines reproduced. Both transitive export sets contain only the three standard axioms |
| Python | [Normal](logs/exact-normal.log) and [optimized](logs/exact-optimized.log) comparisons each matched all 21 reference lines after newline normalization |
| Six [mutations](logs/controls.log) | Spike, wrong jump, zero ordinate, missing mesh cut, excessive rate and missing seam all rejected. All 8 lines of the control log matched |
| Table | `a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2`. The 3,528 Lean entries match the JSON after appending the post-jump and plateau entries |

Both base export SHA-256 values reproduce the supplied Linux receipts exactly. The endpoint counts are requested names with proof values. Declaration counts include their dependencies. The base and extension counts overlap and should not be added.

The two supplied algorithms agree as exact fractions on all four terms, the total residual and the separate low and high folds. The shared table and chart limit their independence. Across 3,525 ordinary cells the chord and midpoint-tangent margins were about \(1.318390807002043\times10^{-6}\) and \(1.3927412565914632\times10^{-6}\). The 26-piece marked return had surplus about \(8.456490861593332\times10^{-5}\) over \(3629/6250\). The four displayed contributions were 0.3769531124025591, 0.16662186258354675, 0.002224901412807457 and 0.034924688509702664. The paper's limiting coefficient enclosure \(2.50484990840<\sqrt{8\log_2(6250/3629)}<2.50484990842\) is specific to this construction.

### Rerun and proof checking

| Export | Named targets | SHA-256 of bundle.ndjson |
|---|---:|---|
| [main](replay/main/export.log) | 116 | `45ab12cb7e3c8cd8e7f7ef69216228e1b732dcd9b96973effcda3f0f5fd18bc8` |
| [binary](replay/binary/export.log) | 5 | `b1a89bd6b115ccc820c1ba5efc31e6693d035381c4bd69358ffa70f153eed090` |
| [proto](replay/proto/export.log) | 29 | `586aeeb00d205d64347dd6559a2ec953d57c906e2884ed693dbb5b6903a70ff1` |
| [local](replay/local/export.log) | 41 | `f2d67c8c6d1a8586769e71776f0a76397f5b6e9d556122d8e52ceb66c1736736` |
| [final](replay/final/export.log) | 94 | `e06ef2847eb197aa0783cbd49e467ac7b8ba159ba89b81e6b049d772b16aac6d` |
| [unconditional](replay/unconditional/export.log) | 120 | `d9ddad266e95d1030dc201c9123072c1d9c5d36efbbfade41c4a31c4cd1782c4` |
| [theorems](replay/theorems/export.log) | 3 | `2c9e4c9ccbf45ec8ff7d63e71e26f15de2cde8c11fdac532dc236e7d094eebf1` |

- [Three requested targets, stock kernel from export](replay/theorems/from-export.log) passed with exit 0 in 245.84 seconds.
- [Expanded 120-target stock kernel replay](replay/unconditional/from-export.log) passed with exit 0 in 319.06 seconds.
- [Expanded module replay](replay/unconditional/modules.log) passed with exit 0 in 184.88 seconds.
- [Fresh import and replay of FamilyJ](replay/unconditional/fresh.log) passed with exit 0 in 381.02 seconds.
- The 29-target, 41-target and 94-target development snapshots each passed all three Lean modes. Their logs are retained under the corresponding replay directories.
- Clean-room compilation has passed 63 of 72 modules at this interim snapshot.
- During the clean build an extra 4,200 MiB Lean limit caused memory failures for FoldTableOrd and FoldPayPivot. I retained those diagnostics, restored the original compiler memory setting for those modules, verified the already successful sources and resumed. The earlier logs are [initial](logs/clean-build.log) and [first resumption](logs/clean-resume.log).

[Command receipts](logs/commands.jsonl) include command arguments, return codes, elapsed times and space samples for the scripted builds and replays. [The final verification log](logs/verify-family.log) records the final linkage, export audit and checker jobs. [The three-target check](logs/check-three.log) isolates the requested results. [The source map](logs/clean-dot/source-map.json) fixes each selected module's path, digest and imported project modules.

The original eight completed prototype modules compiled. The supplied ninth file `FoldTableBridge.lean` failed as anticipated for an in-progress module. I counted 26 primary error headers in [the preserved log](logs/FoldTableBridge-supplied.log), beginning with a type mismatch at line 73. These include failures to discharge rational normalization, sign and denominator conditions. [The repaired bridge](dot/FoldTableBridge.lean) is a separate source. The original remains byte-identical. No original `FoldCount.lean` or `FamilyJ.lean` was present. The four extra prototype test and benchmark files also ran successfully, as recorded in [bench.log](logs/bench.log).

The first harness run encountered a console encoding error while formatting the failed bridge result. The successful base jobs had already produced their own receipts. I corrected the harness and kept the initial error log. A provisional, conditional reduction in [replay/final](replay/final) has 94 targets. It predates the unconditional solution. Use **replay/theorems** and **replay/unconditional** for the final result.

### Independent checker limits

Windows Nanoda 0.4.19 was available. Its stock executable accepted both base exports. On the prototype export its default stack overflowed. A separate copy with the PE stack reserve enlarged from 1 MiB to 256 MiB accepted 5,572 declarations for the 29 named prototype and block-product targets. The [stack log](logs/stack.log) records both digests. The stock leanchecker was used throughout the decisive kernel replays.

The larger ordinary-cell proof made Nanoda resource-intensive. I retained the stack-overflow and memory-guard logs, including checks of smaller subsets. A final single-thread attempt with a 1 GiB stack reserve and the same three-axiom allowlist stopped at the guard with 5,184 MiB available. Its [resource readings](replay/theorems/memory.log) and [outcome](logs/check-three.log) are retained. **There is no successful full Nanoda replay of the new family.** This is a specific limit on independent checker coverage. It does not change the separate stock Lean kernel results. The final negative controls still rejected the removed axiom as expected.

## Fidelity audit against the papers

I checked [Odd-Grid.tex](fs25049-finish/n-staging/latex/Odd-Grid.tex), [Folded-Seam.tex](fs25049-finish/n-staging/latex/Folded-Seam.tex) and [Binary-Bound.tex](fs25049-finish/n-staging/latex/Binary-Bound.tex) against the actual [Family definition](fs25049-work/erdos142-folded-seam-25049/lean/Envelope.lean) and the [chart](family-j-proto/lean/FoldChart.lean).

| Family obligation | Witness and check |
|---|---|
| Every positive \(t,N\) with \(N\le Q^{s\cdot51t}\) | \(s=10^6\), \(m=51t\), odd \(Q=2^{20st}+1\). The larger family domain is retained even though the selection theorem uses the smaller sufficient scale. |
| Positive list length and width | \(B=10^{14}+1\), \(S=B^{s(51t)}\), \(w=1\). An integer list index encodes the shift digits. |
| Coverage of each fixed input | `FoldMass.step` counts suffixes at the current digit under arbitrary remaining offsets and signed powers of two. `FoldRows.depth` and `FoldCount.block` give the block bound. `FoldProduct.family_hits` multiplies it across blocks with the actual indexing. The result is \(S(3629^s)^m\le\mathrm{hits}(5000\cdot6250^s)^m\) separately for each input. |
| Indicator and support | `familyF` checks the support and success of all blocks. `familyF_indicator` and `familyF_supported` apply to the same shifts used in coverage. |
| Payment | The score uses recorded angles shifted by \(1/8\). The signed obstruction and mixed cases are handled before the pivot theorem. At the least differing column, odd \(Q\) preserves separation under powers of two. `FoldPayPivot.family_pays` gives `FoldAll.Pays` for every accepted proper AP. |
| Height range | \(J_0=10^{13}\), \(A_*=4J_0^2+1\), \(J_{\rm budget}=4A_*^s\). The height is \(\lfloor4Q^2\sum f\rfloor\), with \(0\le H<J_{\rm budget}mQ^2\) on accepted inputs. `familyH_range` supplies this bound. |

**Findings and interpretation**

1. I found no numerical or logical counterexample to the discrete implication in the audited sources. The original release explicitly leaves the family as a premise. In particular, the boolean ordinary and enlarged certificates alone do not prove a hit count for the implemented transition function. The extension supplies the semantic and counting argument below.
2. The main paper's compact/Haar route uses a retained volume of at least \(\lambda^s/10000\), existence constants for a compact trim, and a separate scale choice including \(Q=2^{20st}\). Those data alone do not instantiate the exact odd-grid Family contract. The appendix supplies a separate discrete route with \(\lambda^s/5000\), odd \(Q\), a fixed tolerance and integer heights. The formal result follows that route. The compact stratification and Haar proof remain written arguments.
3. The letter \(J\) changes meaning between the separation tolerance and the integer budget. The appendix also describes a cheaper first binning convention. Using its prefactor with the second convention would lose a factor of four. The binary supplement explains the distinction and the Lean specialization uses the larger budget throughout.
4. On a return with fewer than four rows remaining, `returnOk` permits the activation neighborhood because selection of an enlarged row is disabled at those depths. The count can discard those returns and the payment proof handles the implemented convention. The last three depths use explicit bounds with terminal interval \((.08,.12)\). This resolves an apparent ambiguity in the phrase about every return to normal state selection.
5. The low-sheet floor is the maximum across both continuations. The reflected formulas switch at \(131/240+19r/8\), and the second high sheet ends at the smaller of \(253/360\) and \(U\). The proof respects both subintervals on sheet zero where the cut is interior. The lift to a single translated grid avoids assuming equal integer counts on the two sheets. None of these reductions assumes independence of surviving shifts.
6. The conditional language in the preprints and supplied scope files remains accurate for their packaged sources. The additional Lean result is local to this workspace. The release files and their claims were left unchanged.

## How the new proof closes the count

- [FoldSpline](dot/FoldSpline.lean) builds the right-continuous monotone function and a first primitive from the integer knot structure. The zero-width jump preserves the primitive. [FoldLookup](dot/FoldLookup.lean) and [FoldProbe](dot/FoldProbe.lean) connect bounded tree searches to rational evaluation. [FoldCellCheck](dot/FoldCellCheck.lean) uses six kernel reductions covering the 36 blocks. The negative cells use a left-endpoint tangent, with a chord for the subtracted term. On the nonnegative regimes a supporting-line argument proves the interior inequality. The independent minimum for this variant was \(285074557410881/207936000000000000000\), above \(10^{-6}\). `FoldLocal.ord_residual_rat` proves the uniform rational inequality.
- [FoldGridSum](dot/FoldGridSum.lean) proves the permutations for odd grids under signed powers of two. [FoldDiscrepancy](dot/FoldDiscrepancy.lean) telescopes primitive increments on a clipped grid. [FoldBranch](dot/FoldBranch.lean) accounts for open trims and the forbidden activation neighborhood. The ordinary cost is \(12\eta\), with \(\eta=10^{-10}\). The direct and high outer payments each allow \(6\eta\). On the restricted branch, monotonicity makes the 32 right endpoints conservative.
- For the decisive angular estimate, [FoldPenalty](dot/FoldPenalty.lean) and [FoldCharges](dot/FoldCharges.lean) compare a forced row with the ordinary lower bound. The extra floor charges in units of continuation weight are 0.00192, 0.0061 and 0.0171 on the applicable pieces. The flat-state allowance is 0.00081. [FoldFunding](dot/FoldFunding.lean) integrates the resulting affine changes of variable against the first primitive with an explicit grid cost. [FoldPieces](dot/FoldPieces.lean) joins six low pieces and five high pieces. [FoldIntegral](dot/FoldIntegral.lean) proves that their total dominates `FoldCurve.score`.
- [FoldCurve](dot/FoldCurve.lean) proves the score on an interval is bounded below by the smaller endpoint score. It uses supporting lines for the primitive, including the maximum at the early sheet cutoff. [FoldShort](dot/FoldShort.lean) checks the rounded bounds for all 17 endpoints by kernel integer reductions. The 16 payments have integer sum **154933427529** in units of \(10^{-10}\). The restricted sum is **39250873621**. With widths \(d_h=.018/32\) and \(d_r=.036/16\), the final lower sum is
\[
 .3769531118 + .1666218619 + 3.9250873621(d_h-3\eta) + 15.4933427529(d_r-3\eta).
\]
Its exact excess over \(3629/6250\) is **5701419354431 / 2000000000000000000**, approximately **0.0000028507096772155**. `FoldShort.budget` checks the required weak inequality. A [separate Lean test](logs/kernel-test-surplus.txt) checked the exact surplus and its strict positivity with [exit 0](logs/kernel-test-surplus.log). This is a conservative discrete surplus after all of this proof's losses. The larger marked-return surplus above is an untrimmed integral.
- [FoldFinish](dot/FoldFinish.lean) applies those inequalities to the physical angular and enlarged rows. [FoldAssembly](dot/FoldAssembly.lean) combines coverage, support, indicator, payment and height range. [FamilyJ](dot/FamilyJ.lean) specializes the original every-length and eventual results. The generator proposes rounded integers. Their validity is proved inside Lean.

### Separate numerical checks

[The independent envelope calculation](audit_seam.py) reads the table directly, checks its Lean transcription, constructs outward-rounded affine bounds over 386 state intervals, and uses 2,048 seam slices and 32 restricted slices. It gave [a surplus](logs/audit-seam.log) of about 0.00003871115. [The rectangle check](rectangles.py) also tested the finite alternative `FoldFinite.Certificate` by integer arithmetic and conservative primitive rounding. With 8,192 intervals per sheet it passed all 2,048 comparisons over 33,554,432 rectangles. The minimum pre-discount surplus was about 0.0000119421. At 16,384 intervals it passed again. The coarser 4,096 test did not certify the proposed payments. Direct reduction of 128 terms stalled under the test memory budget. The final theorem bypasses this expensive certificate using the 16-interval proof. No external arithmetic output, native evaluation oracle or unproved certificate is assumed.

## Module ledger

The release and the prototype share 22 source-identical modules. Each is listed once in the table and both copies are hashed below. The successful proof build uses 22 release sources, eight original prototype extensions, and 42 sources under `dot`, including the bridge repair. The four standalone tests are additional. An axiom-line count of zero means that module printed no standalone axiom line. The export audit checks its reachable dependencies.

| Source | Compiler status | Printed axiom lines | Function |
|---|---|---:|---|
| [Cut](fs25049-work/erdos142-folded-seam-25049/lean/Cut.lean) | [Pass, clean rebuild](logs/Cut.log) | 6 | Indicator, support and finite interval arithmetic |
| [HeightBins](fs25049-work/erdos142-folded-seam-25049/lean/HeightBins.lean) | [Pass, clean rebuild](logs/HeightBins.log) | 13 | Integer height bin selection |
| [LeastColumn](fs25049-work/erdos142-folded-seam-25049/lean/LeastColumn.lean) | [Pass, clean rebuild](logs/LeastColumn.log) | 9 | Least differing column and divisibility |
| [Transfer](fs25049-work/erdos142-folded-seam-25049/lean/Transfer.lean) | [Pass, clean rebuild](logs/Transfer.log) | 7 | Finite transfer |
| [FoldAll](fs25049-work/erdos142-folded-seam-25049/lean/FoldAll.lean) | [Pass, clean rebuild](logs/FoldAll.log) | 5 | Payment and finite selection |
| [FoldScale](fs25049-work/erdos142-folded-seam-25049/lean/FoldScale.lean) | [Pass, clean rebuild](logs/FoldScale.log) | 9 | Scale, capacity and million-row comparison |
| [FoldAverage](fs25049-work/erdos142-folded-seam-25049/lean/FoldAverage.lean) | [Pass, clean rebuild](logs/FoldAverage.log) | 11 | Finite shift averaging |
| [OddTransfer](fs25049-work/erdos142-folded-seam-25049/lean/OddTransfer.lean) | [Pass, clean rebuild](logs/OddTransfer.log) | 4 | Odd-grid accepted set selection |
| [FoldScore](fs25049-work/erdos142-folded-seam-25049/lean/FoldScore.lean) | [Pass, clean rebuild](logs/FoldScore.log) | 21 | Score arithmetic |
| [FoldGrid](fs25049-work/erdos142-folded-seam-25049/lean/FoldGrid.lean) | [Pass, clean rebuild](logs/FoldGrid.log) | 5 | Grid estimates and margins |
| [FoldGate](fs25049-work/erdos142-folded-seam-25049/lean/FoldGate.lean) | [Pass, clean rebuild](logs/FoldGate.log) | 8 | Gate arithmetic |
| [FoldSigned](fs25049-work/erdos142-folded-seam-25049/lean/FoldSigned.lean) | [Pass, clean rebuild](logs/FoldSigned.log) | 13 | Signed obstruction arithmetic |
| [FoldMixed](fs25049-work/erdos142-folded-seam-25049/lean/FoldMixed.lean) | [Pass, clean rebuild](logs/FoldMixed.log) | 11 | Mixed carry arithmetic |
| [FoldShear](fs25049-work/erdos142-folded-seam-25049/lean/FoldShear.lean) | [Pass, clean rebuild](logs/FoldShear.log) | 13 | Shear arithmetic |
| [FoldPrimitive](fs25049-work/erdos142-folded-seam-25049/lean/FoldPrimitive.lean) | [Pass, clean rebuild](logs/FoldPrimitive.log) | 11 | Primitive updates |
| [CheckFold](fs25049-work/erdos142-folded-seam-25049/lean/CheckFold.lean) | [Pass, clean rebuild](logs/CheckFold.log) | 0 | Release proof endpoints |
| [CheckOdd](fs25049-work/erdos142-folded-seam-25049/lean/CheckOdd.lean) | [Pass, clean rebuild](logs/CheckOdd.log) | 0 | Odd-grid endpoints |
| [CheckInteger](fs25049-work/erdos142-folded-seam-25049/lean/CheckInteger.lean) | [Pass, clean rebuild](logs/CheckInteger.log) | 0 | Integer endpoints |
| [CheckPrimitive](fs25049-work/erdos142-folded-seam-25049/lean/CheckPrimitive.lean) | [Pass, clean rebuild](logs/CheckPrimitive.log) | 0 | Primitive endpoints |
| [Envelope](fs25049-work/erdos142-folded-seam-25049/lean/Envelope.lean) | [Pass, clean rebuild](logs/Envelope.log) | 5 | Original Family predicate and conditional selection |
| [CheckRelease](fs25049-work/erdos142-folded-seam-25049/lean/CheckRelease.lean) | [Pass, clean rebuild](logs/CheckRelease.log) | 0 | Release imports |
| [BinaryBound](fs25049-work/erdos142-folded-seam-25049/lean/BinaryBound.lean) | [Pass, clean rebuild](logs/BinaryBound.log) | 5 | Conditional integer endpoint |
| [FoldRat](family-j-proto/lean/FoldRat.lean) | [Pass, clean rebuild](logs/FoldRat.log) | 4 | Rational modular arithmetic, totals and grids |
| [FoldChart](family-j-proto/lean/FoldChart.lean) | [Pass, clean rebuild](logs/FoldChart.log) | 3 | Physical chart, support and range |
| [FoldTable](family-j-proto/lean/FoldTable.lean) | [Pass, clean rebuild](logs/FoldTable.log) | 2 | Knot table and marked scalar certificate |
| [FoldPayScore](family-j-proto/lean/FoldPayScore.lean) | [Pass, clean rebuild](logs/FoldPayScore.log) | 5 | Score propagation and obstruction |
| [FoldPayNeg](family-j-proto/lean/FoldPayNeg.lean) | [Pass, clean rebuild](logs/FoldPayNeg.log) | 5 | Negative carry cases |
| [FoldPay](family-j-proto/lean/FoldPay.lean) | [Pass, clean rebuild](logs/FoldPay.log) | 1 | Synchronized block payment |
| [FoldPayPivot](family-j-proto/lean/FoldPayPivot.lean) | [Pass, clean rebuild](logs/FoldPayPivot.log) | 1 | Actual least-column payment |
| [FoldTableOrd](family-j-proto/lean/FoldTableOrd.lean) | [Pass, clean rebuild](logs/FoldTableOrd.log) | 2 | Knot structure and ordinary cell arithmetic |
| [DotLocal](dot/DotLocal.lean) | [Pass, clean rebuild](logs/DotLocal.log) | 0 | Intermediate replay imports |
| [DotProto](dot/DotProto.lean) | [Pass, clean rebuild](logs/DotProto.log) | 0 | Prototype replay imports |
| [FamilyJ](dot/FamilyJ.lean) | [Pass](logs/FamilyJ.log) | 3 | Unconditional family, every length and eventual bound |
| [FoldAngle](dot/FoldAngle.lean) | [Pass, clean rebuild](logs/FoldAngle.log) | 2 | Single translated lift and sheet identity |
| [FoldAssembly](dot/FoldAssembly.lean) | [Pass, clean rebuild](logs/FoldAssembly.log) | 4 | Family witnesses from a block or row proof |
| [FoldBand](dot/FoldBand.lean) | [Pass, clean rebuild](logs/FoldBand.log) | 2 | Trimmed step function payments |
| [FoldBranch](dot/FoldBranch.lean) | [Pass, clean rebuild](logs/FoldBranch.log) | 4 | Trimmed branch estimates |
| [FoldCell](dot/FoldCell.lean) | [Pass, clean rebuild](logs/FoldCell.log) | 0 | Strengthened ordinary-cell predicate |
| [FoldCellCheck](dot/FoldCellCheck.lean) | [Pass, clean rebuild](logs/FoldCellCheck.log) | 1 | All ordinary cells by kernel reduction |
| [FoldCellSpec](dot/FoldCellSpec.lean) | [Pass, clean rebuild](logs/FoldCellSpec.log) | 1 | Endpoint inequality from Boolean checks |
| [FoldCharges](dot/FoldCharges.lean) | [Pass, clean rebuild](logs/FoldCharges.log) | 3 | Uniform common-floor charges |
| [FoldConcave](dot/FoldConcave.lean) | [Pass, clean rebuild](logs/FoldConcave.log) | 1 | Interior support and chord argument |
| [FoldCount](dot/FoldCount.lean) | [Pass, clean rebuild](logs/FoldCount.log) | 3 | Terminal depths and uniform block count |
| [FoldCurve](dot/FoldCurve.lean) | [Pass](logs/FoldCurve.log) | 1 | Score and supporting lines for the final endpoint argument |
| [FoldDiscrepancy](dot/FoldDiscrepancy.lean) | [Pass, clean rebuild](logs/FoldDiscrepancy.log) | 2 | Grid discrepancy from primitive bounds |
| [FoldFinish](dot/FoldFinish.lean) | [Pass](logs/FoldFinish.log) | 3 | Angular and enlarged rows with no certificate premise |
| [FoldFinite](dot/FoldFinite.lean) | [Pass, clean rebuild](logs/FoldFinite.log) | 4 | Conditional 2,048-bin alternative and generic nonzero-band lemma |
| [FoldFunding](dot/FoldFunding.lean) | [Pass](logs/FoldFunding.log) | 2 | Primitive lower estimate and joined sheet intervals |
| [FoldGridSum](dot/FoldGridSum.lean) | [Pass, clean rebuild](logs/FoldGridSum.log) | 1 | Signed-scale permutation and sorted mesh |
| [FoldIntegral](dot/FoldIntegral.lean) | [Pass](logs/FoldIntegral.log) | 3 | Sheet integral sum dominates the score |
| [FoldLocal](dot/FoldLocal.lean) | [Pass, clean rebuild](logs/FoldLocal.log) | 4 | Unconditional ordinary residual and ordinary row |
| [FoldLookup](dot/FoldLookup.lean) | [Pass, clean rebuild](logs/FoldLookup.log) | 1 | Table coverage |
| [FoldMass](dot/FoldMass.lean) | [Pass, clean rebuild](logs/FoldMass.log) | 2 | Rational shift masses and one-digit recursion |
| [FoldMassFormula](dot/FoldMassFormula.lean) | [Pass, clean rebuild](logs/FoldMassFormula.log) | 1 | Ordinary mass and normalized primitives |
| [FoldMonotone](dot/FoldMonotone.lean) | [Pass, clean rebuild](logs/FoldMonotone.log) | 3 | Cap and floor comparison and cash nonnegativity |
| [FoldOrdinary](dot/FoldOrdinary.lean) | [Pass, clean rebuild](logs/FoldOrdinary.log) | 1 | Ordinary grid inequality from cell data |
| [FoldOuter](dot/FoldOuter.lean) | [Pass, clean rebuild](logs/FoldOuter.log) | 5 | Restricted monotonicity and preliminary outer bound |
| [FoldPayCheck](dot/FoldPayCheck.lean) | [Pass, clean rebuild](logs/FoldPayCheck.log) | 3 | Direct and high terms and restricted endpoint probes |
| [FoldPenalty](dot/FoldPenalty.lean) | [Pass, clean rebuild](logs/FoldPenalty.log) | 4 | Derivative bounds and activation allowance |
| [FoldPieces](dot/FoldPieces.lean) | [Pass](logs/FoldPieces.log) | 4 | Six low and five high pieces |
| [FoldProbe](dot/FoldProbe.lean) | [Pass, clean rebuild](logs/FoldProbe.log) | 1 | Integer lookup and rational semantics |
| [FoldProduct](dot/FoldProduct.lean) | [Pass, clean rebuild](logs/FoldProduct.log) | 2 | Physical digit decomposition and block product |
| [FoldRect](dot/FoldRect.lean) | [Pass, clean rebuild](logs/FoldRect.log) | 2 | Auxiliary angular rectangle lower bounds |
| [FoldRows](dot/FoldRows.lean) | [Pass, clean rebuild](logs/FoldRows.log) | 4 | Physical branches, continuations and depth induction |
| [FoldSeparation](dot/FoldSeparation.lean) | [Pass, clean rebuild](logs/FoldSeparation.log) | 3 | Separated mass and floor switches |
| [FoldShort](dot/FoldShort.lean) | [Pass](logs/FoldShort.log) | 2 | 17 endpoint proofs and final scalar budget |
| [FoldSmall](dot/FoldSmall.lean) | [Pass](logs/FoldSmall.log) | 1 | Integer probe bounds for the short calculation |
| [FoldSpline](dot/FoldSpline.lean) | [Pass, clean rebuild](logs/FoldSpline.log) | 5 | Global monotone spline with jump |
| [FoldTableBridge](dot/FoldTableBridge.lean) | [Pass, clean rebuild](logs/FoldTableBridge.log) | 4 | Repaired rational segment and primitive bridge |
| [FoldTile](dot/FoldTile.lean) | [Pass, clean rebuild](logs/FoldTile.log) | 3 | Auxiliary grid coverage with rectangles |
| [FoldWitness](dot/FoldWitness.lean) | [Pass, clean rebuild](logs/FoldWitness.log) | 2 | Checked lists and totals for restricted and auxiliary angular paths |
| [Parts](dot/Parts.lean) | [Pass](logs/Parts.log) | 7 | Final diagnostic imports and printed signatures |
| [Supplied FoldTableBridge](family-j-proto/lean/FoldTableBridge.lean) | [Failed as supplied](logs/FoldTableBridge-supplied.log) | — | Separate repaired file selected above |
| [TestRat](family-j-proto/TestRat.lean) | [Pass](logs/TestRat.log) | — | Standalone prototype diagnostic |
| [TestRatAPI](family-j-proto/TestRatAPI.lean) | [Pass](logs/TestRatAPI.log) | — | Standalone prototype diagnostic |
| [TestGrindRat](family-j-proto/TestGrindRat.lean) | [Pass](logs/TestGrindRat.log) | — | Standalone prototype diagnostic |
| [TableBench](family-j-proto/TableBench.lean) | [Pass](logs/TableBench.log) | — | Standalone prototype diagnostic |

## Reproduction in this workspace

The input trees are immutable evidence. The [clean build driver](clean_build.py) accepts a fresh `clean-…` label and uses only its new output directory and the local standard library on `LEAN_PATH`. It records a source map before compilation, checks each source hash, exports the three names and compares their SHA-256 with the retained proof. The following commands can be run from this folder in PowerShell. Use a new label for each additional clean build.

```powershell
. .\env.ps1
& $py -I -B -u .\clean_build.py clean-review
if ($LASTEXITCODE -ne 0) { throw 'Clean build failed' }
$env:LEAN_PATH = "$base\clean-review;$base\toolchain\lib\lean"
& "$base\toolchain\bin\leanchecker.exe" --from-export "$base\replay\clean-review\bundle.ndjson"
if ($LASTEXITCODE -ne 0) { throw 'Export replay failed' }
& "$base\toolchain\bin\leanchecker.exe" --verbose --fresh FamilyJ
if ($LASTEXITCODE -ne 0) { throw 'Fresh replay failed' }
```

For quick review, [the three-target export](replay/theorems/bundle.ndjson) can be passed directly to `leanchecker --from-export`. [rerun.py](rerun.py) contains the base and exact commands and the repaired prototype build. [verify_family.py](verify_family.py) is the current expanded verification driver. [evidence.py](evidence.py) rechecks source and archive integrity. The first-pass diagnostics, intermediate exports and older scripts are retained for traceability. Their provisional module names and counts should be read in the order described above. All claim-bearing Lean sources are pinned below.

## Complete compiler axiom output

The following is the [deduplicated verbatim output](axioms.txt) by declaration, including the original base declarations. Diagnostics for the uncorrected bridge and other failed development attempts are separate from these successful-build records.

<details>
<summary>276 distinct printed declarations</summary>

```text
'C4cHeight.count_bin_map_filter' depends on axioms: [propext]
'C4cHeight.covered_length_le_total' depends on axioms: [propext, Quot.sound]
'C4cHeight.exists_max_count' depends on axioms: [propext, Quot.sound]
'C4cHeight.finite_bin_average' depends on axioms: [propext, Quot.sound]
'C4cHeight.height_bin_average' depends on axioms: [propext, Quot.sound]
'C4cHeight.height_layer_ap_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'C4cHeight.height_layer_ap_free_indexed' depends on axioms: [propext, Classical.choice, Quot.sound]
'C4cHeight.same_bin_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'C4cHeight.same_bin_excludes_large_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'C4cHeight.same_bin_second_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'C4cHeight.totalCounts_cons_covered' depends on axioms: [propext, Quot.sound]
'C4cHeight.totalCounts_cons_mono' depends on axioms: [propext, Quot.sound]
'C4cHeight.totalCounts_le_cap' depends on axioms: [propext, Quot.sound]
'FamilyJ.eventual_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FamilyJ.everyLength_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FamilyJ.family_of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'FamilyJ.family_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteTransfer.bounded_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteTransfer.count_labels' depends on axioms: [propext]
'FiniteTransfer.covered' depends on axioms: [propext, Quot.sound]
'FiniteTransfer.find_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteTransfer.layer_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteTransfer.length_labels' depends on axioms: [propext, Quot.sound]
'FiniteTransfer.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldAll.allNEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldAll.coefficient' depends on axioms: [propext, Quot.sound]
'FoldAll.finiteSelection' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldAll.rate51' does not depend on any axioms
'FoldAll.rateAmplify' depends on axioms: [propext, Quot.sound]
'FoldAngle.angular_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldAngle.sheets' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldAverage.boundedKeys' depends on axioms: [propext, Quot.sound]
'FoldAverage.constantTotal' depends on axioms: [propext]
'FoldAverage.eighthShiftTotal' depends on axioms: [propext, Quot.sound]
'FoldAverage.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldAverage.endpointBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldAverage.independentBlockHits' depends on axioms: [propext, Quot.sound]
'FoldAverage.parentAverage' depends on axioms: [propext, Quot.sound]
'FoldAverage.rotationTotal' depends on axioms: [propext, Quot.sound]
'FoldAverage.swapTotals' depends on axioms: [propext, Quot.sound]
'FoldAverage.total_add_pointwise' depends on axioms: [propext, Quot.sound]
'FoldAverage.total_mul_left' depends on axioms: [propext]
'FoldBand.band_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBand.bands_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBinary.eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBinary.expGate' depends on axioms: [propext]
'FoldBinary.growth' depends on axioms: [propext, Quot.sound]
'FoldBinary.scaleLarge' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBinary.strictMargin' does not depend on any axioms
'FoldBranch.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBranch.ordinary_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBranch.restrict_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldBranch.safe_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCell.checked_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCharges.charge_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCharges.charge_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCharges.charge_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldChart.J_budget_pos' depends on axioms: [propext, Quot.sound]
'FoldChart.familyH_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldChart.runBlock_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldConcave.interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCount.block' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCount.family_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCount.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldCurve.between' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldDiscrepancy.discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldDiscrepancy.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldEnvelope.blockMargin' depends on axioms: [propext, Quot.sound]
'FoldEnvelope.chooseScale' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldEnvelope.everyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldEnvelope.hitRate' depends on axioms: [propext, Quot.sound]
'FoldEnvelope.leastAbove' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFinish.angular_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFinish.outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFinish.rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFinite.eventual_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFinite.everyLength_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFinite.family_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFinite.seam' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFunding.fund' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldFunding.primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldGate.below' does not depend on any axioms
'FoldGate.binExclusion' depends on axioms: [propext, Quot.sound]
'FoldGate.lossRatio' does not depend on any axioms
'FoldGate.overhead' does not depend on any axioms
'FoldGate.separatingColumn' depends on axioms: [propext, Quot.sound]
'FoldGate.separationNumerator' depends on axioms: [propext]
'FoldGate.smallPower' does not depend on any axioms
'FoldGate.strictGate' does not depend on any axioms
'FoldGrid.buildBase' depends on axioms: [propext]
'FoldGrid.diagonalNonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldGrid.gapAtPivot' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldGrid.multipleEarlier' depends on axioms: [propext]
'FoldGrid.pivotRemainder' depends on axioms: [propext, Quot.sound]
'FoldGridSum.sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldIntegral.angular_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldIntegral.lower_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldIntegral.sheet_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldLocal.family_of_seam' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldLocal.ord_residual_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldLocal.ordinary_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldLocal.rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldLookup.lookup_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMass.good_single' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMass.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMassFormula.formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMixed.congruent_near' depends on axioms: [propext, Quot.sound]
'FoldMixed.endpoint_parent_raw_signed' depends on axioms: [propext, Quot.sound]
'FoldMixed.endpoint_raw_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMixed.endpoint_raw_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMixed.endpoint_retained_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMixed.endpoint_sheet_one_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMixed.endpoint_sheet_zero_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMixed.midpoint_parent_raw_signed' depends on axioms: [propext, Quot.sound]
'FoldMixed.midpoint_raw_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMixed.negative_midpoint_high' depends on axioms: [propext, Quot.sound]
'FoldMixed.seam_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMonotone.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMonotone.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldMonotone.smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldOrdinary.from_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldOuter.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldOuter.outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldOuter.restricted_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldOuter.rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldOuter.split_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPay.runBlock_sync_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayCheck.atR_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayCheck.direct_pay' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayCheck.high_pay' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayNeg.neg_carry_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayNeg.neg_carry_ord' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayNeg.neg_carry_restr_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayNeg.neg_carry_seam_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayNeg.neg_carry_seam_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayPivot.family_pays' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayScore.scoreAux_stopped' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayScore.signed_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayScore.signed_obstruction_stepOrd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayScore.step_gap_pays' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPayScore.step_wrap_pays' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPenalty.all' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPenalty.post' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPenalty.pre' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPenalty.subtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPieces.extra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPieces.high_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPieces.low_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPieces.low_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.advance_append' does not depend on any axioms
'FoldPrimitive.left_zero_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.nonnegative_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.prefix_ext' depends on axioms: [propext]
'FoldPrimitive.right_zero_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.split_error1' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.split_error2' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.split_error3' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.split_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.split_in_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldPrimitive.zero_width' depends on axioms: [propext]
'FoldProbe.probe_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldProbe.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldProduct.family_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldProduct.product_count' depends on axioms: [propext, Quot.sound]
'FoldRat.floor_defect_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRat.frac_mod_ap' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRat.independentBlockHits_le' depends on axioms: [propext, Quot.sound]
'FoldRat.rtotal_mul_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRect.cash_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRect.sheet_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRows.angular_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRows.depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRows.ordinary_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldRows.restrict_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScale.B_odd' does not depend on any axioms
'FoldScale.Q_odd' depends on axioms: [propext, Quot.sound]
'FoldScale.Q_square' depends on axioms: [propext, Quot.sound]
'FoldScale.bernoulli' depends on axioms: [propext, Quot.sound]
'FoldScale.capacity' depends on axioms: [propext, Quot.sound]
'FoldScale.doublingChunk' depends on axioms: [propext, Quot.sound]
'FoldScale.endpoint' depends on axioms: [propext, Quot.sound]
'FoldScale.millionMargin' depends on axioms: [propext, Quot.sound]
'FoldScale.symbolicMargin' depends on axioms: [propext, Quot.sound]
'FoldScore.digit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.digit_defect_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.full_gap_prefix_stop' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.full_wrap_prefix_stop' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.gap_pays' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.no_stop_gap_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.nonnegative_digit_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.nonnegative_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.nonnegative_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.paid_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.prefix_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.quadratic_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.radix_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.score_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.score_defect_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.shift_eighth' depends on axioms: [propext, Quot.sound]
'FoldScore.sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.stopped_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.stopped_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldScore.wrap_pays' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSeparation.common_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSeparation.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSeparation.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.clipped_signed_sum' depends on axioms: [propext, Quot.sound]
'FoldShear.common_threshold_branches' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.equal_u_same_endpoint_sheet' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.fresh_raw_zero' depends on axioms: [propext, Quot.sound]
'FoldShear.full_shear_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.inherited_all_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.inherited_raw_zero' depends on axioms: [propext, Quot.sound]
'FoldShear.negative_u_branches' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.negative_u_opposite_sheets' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.phase_sum_after_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShear.raw_parent_sum' depends on axioms: [propext, Quot.sound]
'FoldShear.raw_seam_sum' depends on axioms: [propext, Quot.sound]
'FoldShear.seam_shear_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShort.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldShort.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.activatedNextOrdinaryPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.activatedSeamEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.activatedSeamMidpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.clippedCapWidth' depends on axioms: [propext, Quot.sound]
'FoldSigned.forcedAllLow' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.freshNegativeSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.halfSumUnique' depends on axioms: [propext, Quot.sound]
'FoldSigned.lowPropagation' depends on axioms: [propext, Quot.sound]
'FoldSigned.ordinaryWidth' depends on axioms: [propext, Quot.sound]
'FoldSigned.signedCommonThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.signedFloorCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSigned.terminalInterval' depends on axioms: [propext, Quot.sound]
'FoldSigned.terminalNarrowInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSmall.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSpline.P_rat_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSpline.P_rat_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSpline.P_rat_one_of_ge_p_star' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSpline.U1_rat_antideriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldSpline.spline' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTable.enlarged_surplus_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTable.table_mono_ok' depends on axioms: [propext]
'FoldTableBridge.evalSegRat_0_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTableBridge.evalSegRat_1_antideriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTableBridge.toRat_evalSeg0' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTableBridge.toRat_evalSeg1' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTableOrd.knot_struct_ok' depends on axioms: [propext]
'FoldTableOrd.ord_all_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTile.combined' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTile.grid_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldTile.one_bin' depends on axioms: [propext, Classical.choice, Quot.sound]
'FoldWitness.sumA' does not depend on any axioms
'FoldWitness.sumR' does not depend on any axioms
'IntervalCut.average_witness' depends on axioms: [propext, Quot.sound]
'IntervalCut.cube_slice' depends on axioms: [propext, Quot.sound]
'IntervalCut.cut_apfree' depends on axioms: [propext, Quot.sound]
'IntervalCut.odd_base_adjustment' depends on axioms: [propext, Quot.sound]
'IntervalCut.slice' depends on axioms: [propext, Quot.sound]
'IntervalCut.total_blocks' depends on axioms: [propext, Quot.sound]
'LeastColumn.cancel_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeastColumn.divide_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeastColumn.divisibility_gap' depends on axioms: [propext, Quot.sound]
'LeastColumn.earlier' depends on axioms: [propext]
'LeastColumn.first_failure' depends on axioms: [propext, Quot.sound]
'LeastColumn.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeastColumn.least_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeastColumn.residue_endpoints' depends on axioms: [propext, Quot.sound]
'LeastColumn.shifted_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddTransfer.acceptedEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddTransfer.averageLower' depends on axioms: [propext, Quot.sound]
'OddTransfer.oddGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddTransfer.rowsLower' depends on axioms: [propext, Quot.sound]
'eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
'everyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'familyJ' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## SHA-256 inventory

[Machine-readable manifest](source-sha256.txt). The inventory includes every packed file, the archive, the brief, the exact and Lean sources, the three TeX and PDF pairs, the authored source and drivers, the auxiliary certificates, and the checker configurations. Paths are relative to the workspace. A digest covers raw bytes including any line endings. Compiler output, toolchain libraries and routine logs are excluded from this source inventory. The decisive binary exports are hashed separately above.

<details>
<summary>220 files with SHA-256</summary>

```text
01509da2f556f90ff63db8a9c4e7f94a38ad8063d1d557fbf1a078b7ac07d976  DOT-BRIEF.md
b333455834862294168b2d4cd1fa486daa851286425d595c489a17fe78fed8c5  audit_seam.py
d43144409395a507e2cf23ac7908c1281689b17d50f785da1f9f265e0b857262  check_extra.py
263378067982dfcaec5c654b58a7098f98913ae1b4958a744c847ef2083f8603  check_segments.py
76968e5da765926a68e19a00635c4e4c5f7bb39f0ebf17db11120bbdf20fe075  check_three.py
54cad4f570888e8211403c39c5cab75131d123eea0d8b5401423c6d7a4534eb9  clean_build.py
e29ef3e90f5a7c482c7217cd4723fd11a182e3762d482fc2ca5af8045a77aeab  dot/DotLocal.lean
d499e2727926bfab1b37a491c31e712e53125ff137878ce5ef6efc9b912fecac  dot/DotProto.lean
5febf938aef57c31fa6ddc47b2a40a63830273007c8e1d7e444bc51b834ad63f  dot/FamilyJ.lean
78e270ecdd5eb65d86efc3e2bc496ddb1c67342d1e8a3ef1ccefc3f88fbcc22e  dot/FoldAngle.lean
7c573bc9e528b237eb656ada2a309833a9cb1d346e72e50364b326f85a6de357  dot/FoldAssembly.lean
cdd03c9ad00eb777d21366b315d7f475fce358478a775b9ee80bba91876f1ee7  dot/FoldBand.lean
6caabd9712a6b79dc0e275a5b23f5cde05428d05ae9606eb512c3dad6f5f0a74  dot/FoldBranch.lean
db8e32bfc8cb76945cf3be6e9f17b923ecaf6e925b8bb0f5678ff93a3ec5e07a  dot/FoldCell.lean
96eff9fa4ef22ebac5d044ee4eb9c377844f086f51eef15ae024ad17bc7e53e1  dot/FoldCellCheck.lean
e0b678c5a9534e4bd51dcbdb66526f90a0a3a387f6dc2209f7331f5f15797ef9  dot/FoldCellSpec.lean
07ccd8b5c8b19ee6a6e3ff1eb712888e3d8153c88bf60e548d7fae1e4a5a29ed  dot/FoldCharges.lean
7db20a4f2c18dd7c0845962e0f832c8f5f6f10bdd1d374c716dd792ef5e8582a  dot/FoldConcave.lean
f4fb609e98769397448ad9cdd7fe426a909e2ec20bf395d30e5c27bb5396d886  dot/FoldCount.lean
6d2ebabd4f861678ffbd029ebd0c588c932e85b6dbfce3906b0e32c38ada3258  dot/FoldCurve.lean
c4311077b6a986946533245fbea7c5126f6d609f195b45f8f30d52290941bd51  dot/FoldDiscrepancy.lean
a303be775016a641b8e738ce1b9c90bbcd595291727d6940c7d8405dfe4bda71  dot/FoldFinish.lean
a8faee66748e1e95f2264168f6ca1f0603567c992180faa9521e951004b5cc0b  dot/FoldFinite.lean
5072d5136dafc66f4540e78baae59ba859f1a3f421247e6b4a1accf36b28ca31  dot/FoldFunding.lean
bab0b52e0f64016b47cf03d28ae0a3bf3f30b66cf9b7c143128c835b4c7e4416  dot/FoldGridSum.lean
8fcc2fe399d435fa5364d1a01f89ede76d4347d0528fa105af005f2a8aa061d6  dot/FoldIntegral.lean
b93ecab943bbbab0710671f26a56084815e12f83f999ee39c44ca19fd6a33ec5  dot/FoldLocal.lean
3c7444db69ccae32c7794a798e43bab6fc66b4bc5a2db6c8bf2b797b57e660c6  dot/FoldLookup.lean
9ed0c8461018f1b224fe65943ed6a72fae1100e753f1326378233aa942dcd580  dot/FoldMass.lean
66ed9d71d1c7b190ba88418c0b00951782d727a8386ce64a5c9ac0c4f5b844e3  dot/FoldMassFormula.lean
11b9759a1c4cbf9a74ebcf23fbff04e01698ff2f82e228e7f976a723d95af4f6  dot/FoldMonotone.lean
4022bae6279e0427a6b9110a50689ebf3ac138005c06c1fef3fcedb974210ff9  dot/FoldOrdinary.lean
3b4e3262b32e7a3385ecc373ee98a84f4ad6196cb8066fd84a08d520c2ad1878  dot/FoldOuter.lean
685867aa8c2938bf2cccb4fe56b82b0223be75641b4cc3ea6aa01307b82c5e8a  dot/FoldPayCheck.lean
b548aa849b2ad9c7ad6f6a5083e456ccdb0c8315015642b744083f10176d4249  dot/FoldPenalty.lean
68baedc6a11f095c5d0edc42b6fc649869a88dc3dffae01a1a65c393b5dd5d08  dot/FoldPieces.lean
aaba438c9c3d8d6ffc77022512804d6e462a095d43b5a6a70c5b809f8e246913  dot/FoldProbe.lean
b15bbd1a1b998a5ed1c1027422d8ec75a70da80a97d5c30dc2f2eef2e7de7d51  dot/FoldProduct.lean
54ced675fface1837be0ec8ac350641ff5b297fee0d608037d352274e1326ca9  dot/FoldRect.lean
3e1f3c127e2a555fe027f15c41e7d1b060987842c68344cddcc5775820bbdb84  dot/FoldRows.lean
5cc5efdfafda9f1db8d1b6c1ede29ba46be2930c8fa74eb6cb6d2e1217b9182b  dot/FoldSeparation.lean
dbec8d7824a8f264b28efd53782f60939dd9f765397539cb39fb84d24714ed4a  dot/FoldShort.lean
913b202d1a8368e1b0322313a3fa76eef8db710d91d99087e93c08745cf3b6e1  dot/FoldSmall.lean
eedf09443c8fce13ba1586681d8d58fe60c56af5747d32a224da918a784a2952  dot/FoldSpline.lean
b352a6a272239c3fb2f0fd33bf5ac11b445053597f71ba826ed2a7ff46ba9828  dot/FoldTableBridge.lean
52eded90ea28861d629b9ee425718f930f97605926095b0b3eea5fd3c49a7df2  dot/FoldTile.lean
3fe1ae05675190f8260f4257dee03f29dd6435e7858da76352d60ca8560a783d  dot/FoldWitness.lean
a72c8973099a9a4578b996fe971390f7916284ebeba3175aa70c06937f58c2e4  dot/Parts.lean
a11595f82d3528b12119d9132bf290b27558913b35754ec9f1255c2c262eeb7b  env.ps1
1bb6ef7a143054faeea2b7af955d6352f057ca44d044c72b41756268842ee98f  evidence.py
92947ad595db8f6a358eb221f334b8fad17f2e93bca3ebaa2678e7b597b08f65  extra_replay.py
6336473bf446d29dac07d50471a31fb52197397664b78e05d50c5193d70c3c90  family-j-proto/STATUS.md
6a152ed2705272b726fa3dae22ec4c50ff266dcd51591cc5fc5c91b59b0e66f7  family-j-proto/TableBench.ir
88bea334c0ebdf2a9adec1d90709368b05de91696601b58533aac953ac8495fa  family-j-proto/TableBench.ir.sig
6b4db046b738f0962dcbd2daf3b0b9050f102d40060c9c9325ab2a63d0577237  family-j-proto/TableBench.lean
ce637f4c355c04561e1d4a515388648134e47934f7fe8cfeb50bc62900f99cae  family-j-proto/TestGrindRat.lean
1fc3223535ee72ce90005d284a82c71d3a493d0a85913b01cadf9b284baca145  family-j-proto/TestRat.lean
f1cd8de20e650dbe7beabf0373c1d508e233fa537df6ee7b5a23d1f1b2a26a7e  family-j-proto/TestRatAPI.lean
66aa49d1538c12e7c6a57be83a0f659d4d3b7fe33c5bf2cf9d3176d86c6a2443  family-j-proto/bench-cfg.json
a7c5226867a25ef9c1aaab733f1ff41422dbe16610b181f3de92de076588c9ad  family-j-proto/bench-term.txt
25ae0519d8eebf1e3b3507b394af1c932dd0002b11a251dfdbd7c00a97185419  family-j-proto/lean/BinaryBound.lean
2d8959990b16d30a491222a6720063df585a1b3cdf11332829dbeaf2211d9a69  family-j-proto/lean/CheckFold.lean
fe6823f0bdc49458f69571b7a938e590885c5f45c863dce8bf957e3ff37c7c3a  family-j-proto/lean/CheckInteger.lean
d726a31cdca9559a74b6fc2da209f8c70cbac0452c17249737b5990283619dc9  family-j-proto/lean/CheckOdd.lean
192d3e62d2c47e11a6c6b6fc9685adc3c3a96baba49197bdafd2ba686e1048c7  family-j-proto/lean/CheckPrimitive.lean
734eea3b89e3c41823ec172e69fe6ef903792d48bdbff833c5510acaa884f5c8  family-j-proto/lean/CheckRelease.lean
310dea886cc165114196fbcf727b8d405b2255c5efe7468cc109f7e17bb55ede  family-j-proto/lean/Cut.lean
6808661a850015843fd6bc32d58ed3eac37be7706b280f24d86e83f98fd70a56  family-j-proto/lean/Envelope.lean
15303c8aed9a93928a797e1904741dec0468421d87cabb008cfb55fedfef118e  family-j-proto/lean/FoldAll.lean
d2c4269c4d36e86c65b55a7f6be8aa6df9582f99fb4c6727a175f8f66643f393  family-j-proto/lean/FoldAverage.lean
5d5895c9caf756aeb3841ce5dc8e45984124890592bbf0809c5f1cea68850426  family-j-proto/lean/FoldChart.lean
aa05fabc431175ddf9b7d7efc468f08b788a6c307ce49930964180658d4789e9  family-j-proto/lean/FoldGate.lean
c9516e32e0a0837a186609b8c55822f8667343f81e051d7501c8968bb701d2b2  family-j-proto/lean/FoldGrid.lean
adb080735a5fb0c5d4ba56922608674c346dce4eadc829aabe5b65b8a7493e36  family-j-proto/lean/FoldMixed.lean
acd3f484e6273490c829767d8c3e36410524283056640e7e6f0f61ece5a6c4e5  family-j-proto/lean/FoldPay.lean
248c094e56bb683762cfbf6d65d2eccb6dc78e6ebe77aa11b42434186dcd38a1  family-j-proto/lean/FoldPayNeg.lean
a7d16c965b039050801d6e3e79651fd92c7a68896ae6ad1cd8240fcd70cadfb4  family-j-proto/lean/FoldPayPivot.lean
5580c2244a371d23156998f90bc245af94be8a9cdbc9f9cd1c53499acf5eda8d  family-j-proto/lean/FoldPayScore.lean
2474af839d326628af4e9449154cf37d00749360bbc955d62373c7d5287710c8  family-j-proto/lean/FoldPrimitive.lean
207bade07b6f45cf33120b88f5d8268037ac41b12a4752d3e4efa10330ba9e63  family-j-proto/lean/FoldRat.lean
95fe2d3eecf1f4f6abaa7d2ad956dff09653c135c2567372c9e00ba02da3fd6b  family-j-proto/lean/FoldScale.lean
d40dbc23073cdbb826ae71a988cf615baa0c6575bf4d0900d72aa63ff2c0f7ca  family-j-proto/lean/FoldScore.lean
871084d09f577d32d190f75a4ff5446293ced8b7d3bd072622bdc5d65a3d7d56  family-j-proto/lean/FoldShear.lean
a34679247cc0d41d326a93c691c2d6cfce7c161fcb00d95b2a93a6b04370e72f  family-j-proto/lean/FoldSigned.lean
f5c0cd25b3cf5548bb3a156fbe0a1e44a25ef336856abd8cdc610715b9e3c31a  family-j-proto/lean/FoldTable.lean
4fa48f6d511aa8b7a245c444246c1db7a8e08999509e1996ed0d696e08d0fe90  family-j-proto/lean/FoldTableBridge.lean
55a7fcd37ee74fdc36806f1d75abc72a8375eb9c709acc5fda8e6010bd8e8386  family-j-proto/lean/FoldTableOrd.lean
03c18b935c2309b8c66fe8033ca388fa4a090c56e5ac1eec5dfaecc75daf3366  family-j-proto/lean/HeightBins.lean
7a359714096838a0566c1504bdcaa6a8e26f34a5662874b05ce6c9a42c40b326  family-j-proto/lean/LeastColumn.lean
fd1e604b2f06a813aa1286addaf88cc28226cdb2e6fa79c69303bf31e49ad84d  family-j-proto/lean/OddTransfer.lean
f700840e6e3451c04f962afbc092c9ad95a11e4b0adf25858195c1a2aae678f7  family-j-proto/lean/Transfer.lean
1a74ae3390cb9015ef9f2627cb49b8d86dfd15d63ca04e4ac9efcb828db1028f  familyj-pack.tar.gz
7c1d36cecdec83c92551dbedbcfd78754e5b61149e1bf6411b83460d579a5f82  fs25049-finish/n-staging/Binary-Bound.pdf
41796c875a98bec2a34aed5cd3f5cf5989499f98c87fa896e7a3c454a745e881  fs25049-finish/n-staging/Folded-Seam.pdf
bf9cf8852e3a5462bf9ecf99819435dfd720ada9b68fa30c3cebda9229d48fb3  fs25049-finish/n-staging/Odd-Grid.pdf
7023035fe41577178053b9139d7e98eff83a751c89059f32e2a851c3db97e455  fs25049-finish/n-staging/latex/Binary-Bound.tex
78abea48e752d33f6b1aeb87e455345837ac7e5a69736c527394918266de2487  fs25049-finish/n-staging/latex/Folded-Seam.tex
cf749e40e565af7b985b3c4adb78c3bbff4c10d9dde344cf356c65fc5f12b5eb  fs25049-finish/n-staging/latex/Odd-Grid.tex
ad56a3232f8d6842ce9fb5aa9805456e7acd93b0eaa0c8bd844cae46987654b0  fs25049-work/erdos142-folded-seam-25049/.zenodo.json
84506a8cb33c296cc473f46d7bc13cf440a2ea31956e7599e21ac70182e7dfea  fs25049-work/erdos142-folded-seam-25049/CITATION.cff
cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30  fs25049-work/erdos142-folded-seam-25049/LICENSE
6c699a4964c8f5a1c0df6f0a6d66564c1f6afd4fd5393855ec7ff5cbbbf59c85  fs25049-work/erdos142-folded-seam-25049/NOTICE
f1650c4b6be3fd325cb3bf826b9ef7f8ef7df69d8e0a96d0b3e4e7fe51351c1a  fs25049-work/erdos142-folded-seam-25049/README.md
7aa92dbdf695058b1687ffed920effdf932087f3d47294bd867634be2b3fd557  fs25049-work/erdos142-folded-seam-25049/SCOPE.md
55a7a1e6595095878f9a81624286ec1a2a86151cc07946127b4b1e8c20003737  fs25049-work/erdos142-folded-seam-25049/SHA256SUMS
aac80696843f512028209d03f6f48a96a4f713f143c8e9aac2a36f4879c21986  fs25049-work/erdos142-folded-seam-25049/SHA256SUMS.tsr
5b2ccac137f19075eebfb44eecdf52a154f2b633c4d599015b23e4a7479a230c  fs25049-work/erdos142-folded-seam-25049/SOURCES.txt
379472c69ede45ae8c17ca11de613a316f107bfde427e88e4e73205a00b8ef79  fs25049-work/erdos142-folded-seam-25049/STATEMENT.md
c5fa4896973d5439176d0981683cf1b33af860eef826f78d26ef75a5421b47dc  fs25049-work/erdos142-folded-seam-25049/asset.json
f50575c5d2cc76f458d59a470c0f58e5ea3bb8a4e5b15747efcf915ed30d0645  fs25049-work/erdos142-folded-seam-25049/audit-export.py
a0bb4980e8479c144579bf900c722b9144493787f04ffab65785b426a8061589  fs25049-work/erdos142-folded-seam-25049/binary/endpoints.txt
030afa71b232dbf94032e58d038af6ad16cd0a153db15f88017efda396330e7d  fs25049-work/erdos142-folded-seam-25049/binary/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  fs25049-work/erdos142-folded-seam-25049/binary/negative-config.json
bab545fce4923600847cc4932ca52cdd465b10d514d63a9201e68fdb8b4d8ef1  fs25049-work/erdos142-folded-seam-25049/checks/BinaryBound.log
6f12f22d41d84698ccbf68af0134408ad359d5ce12fcf233176bd614e9d57249  fs25049-work/erdos142-folded-seam-25049/checks/CheckRelease.log
eb0800a8e2b2208c7162d6455d18ed72429e574f5b435b75fa939a7f2c64d509  fs25049-work/erdos142-folded-seam-25049/checks/Envelope.log
7d18ef0407d923c10cd09bbe0727892b80ec083930c16001437d17de388bf420  fs25049-work/erdos142-folded-seam-25049/checks/axioms.txt
06dc302a6aeefc3fa1aad9893c11ea7cc4810a35a866fed26f78b9388b6d5517  fs25049-work/erdos142-folded-seam-25049/checks/binary/export.txt
ae73fc8c8f6fc9fe8a28c4b5d442dd419e0d08de7df59a12b0259196fd4c408e  fs25049-work/erdos142-folded-seam-25049/checks/binary/fresh.log
b4a5a2119e1d34b46527d63317f417c74261b65eeb93f14026389da2519c2ead  fs25049-work/erdos142-folded-seam-25049/checks/binary/from-export.log
d2c11564e916ad4a51a9ce1ecd4177adee629bdfab09e92ef5bc7eb6b504fbb3  fs25049-work/erdos142-folded-seam-25049/checks/binary/modules.log
91109f7c0bd42e8df77fecbcb0e8543c0dd30b06e21c2877f260d8fbf21e3f93  fs25049-work/erdos142-folded-seam-25049/checks/binary/named-term.txt
9fdc127e6069c6c875e1f735138605146f48469d03cf2e41c2c2ed9d325a389e  fs25049-work/erdos142-folded-seam-25049/checks/binary/named.log
515bbe599561c36418e74bc41ae404d788e760890692db2906c0427822fcfa9a  fs25049-work/erdos142-folded-seam-25049/checks/binary/negative.log
9d61e3bf18520f015607c2bb7a1d665d978a304dc6a58114ef94e6eafce6c99e  fs25049-work/erdos142-folded-seam-25049/checks/build.log
86e46d769c38e685ea8e7f4a5ec8a2586ec864bb4b7636a3fb976b66149808fc  fs25049-work/erdos142-folded-seam-25049/checks/comparison-O.txt
86e46d769c38e685ea8e7f4a5ec8a2586ec864bb4b7636a3fb976b66149808fc  fs25049-work/erdos142-folded-seam-25049/checks/comparison.txt
85e38c8faa4e79f117d5fbad5b25b2403c25766dc6d461c7447b6f79fc76e1c0  fs25049-work/erdos142-folded-seam-25049/checks/main/export.txt
7a51097c19ddd27b097764154a2d7aa71ce9360a1582018d8e8f2894b0e02e77  fs25049-work/erdos142-folded-seam-25049/checks/main/fresh.log
b4a5a2119e1d34b46527d63317f417c74261b65eeb93f14026389da2519c2ead  fs25049-work/erdos142-folded-seam-25049/checks/main/from-export.log
b606e2dc881766fe1a3241a24a44c12ff95d576eec83565c512b8d70a578ce37  fs25049-work/erdos142-folded-seam-25049/checks/main/modules.log
f76045aa330e4a80ca0998ffb1646d87138e12e3e27580a6eb61b17338ed0eb8  fs25049-work/erdos142-folded-seam-25049/checks/main/named-term.txt
8e1e721cfa4ffe139910965a9dfb183e97d82c52dcfccbd0b7cb9c3005bdd363  fs25049-work/erdos142-folded-seam-25049/checks/main/named.log
515bbe599561c36418e74bc41ae404d788e760890692db2906c0427822fcfa9a  fs25049-work/erdos142-folded-seam-25049/checks/main/negative.log
835c91105a990506a56f7065f4053cb72e9716623325068ca8fdacf1aa384ddb  fs25049-work/erdos142-folded-seam-25049/checks/rejections.txt
6329a3e066dc2055111babd2ca594bf6ce64703a73951a43d48bda9cb84c8578  fs25049-work/erdos142-folded-seam-25049/codemeta.json
feaab2df58d3ab17379f8566bbc6b5f0f651d0e6ad6a58abb7d485b053beca70  fs25049-work/erdos142-folded-seam-25049/docs/folded-seam-review.html
cb28e189f0d7692048310e41f9864452704c56032c2d57d6e862c13b5a71754d  fs25049-work/erdos142-folded-seam-25049/endpoints.txt
82d47c31dfcc46dfc3aa1efb15c9d89e568b7a564b02b286b98c4d1961ea98cd  fs25049-work/erdos142-folded-seam-25049/env.sh
b6a7e8dce0ed2a2eeb2c0f7866ceaf85d64cab896ea0f7714d7a55f5b9092d0e  fs25049-work/erdos142-folded-seam-25049/exact/compare.py
c9fa7aeaceceecb04f5e8d0fcaf82d21666b33ff62de52b4fa1bee45d3eedc13  fs25049-work/erdos142-folded-seam-25049/exact/controls.py
eedd0cf9b38bb8e831c8b9cd85215011e69516e929446f2c2352a6ee3c4f5fb1  fs25049-work/erdos142-folded-seam-25049/exact/one.py
1a7675707907352165bd05833ef651721507ee9b96b7a7d9b1e7e7e8be2231f6  fs25049-work/erdos142-folded-seam-25049/exact/propose.py
a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2  fs25049-work/erdos142-folded-seam-25049/exact/table.json
4a125cb7487b315f375f94eef2c22db0e0257f794db32722d29d3fa703dc487d  fs25049-work/erdos142-folded-seam-25049/exact/verify.py
25ae0519d8eebf1e3b3507b394af1c932dd0002b11a251dfdbd7c00a97185419  fs25049-work/erdos142-folded-seam-25049/lean/BinaryBound.lean
2d8959990b16d30a491222a6720063df585a1b3cdf11332829dbeaf2211d9a69  fs25049-work/erdos142-folded-seam-25049/lean/CheckFold.lean
fe6823f0bdc49458f69571b7a938e590885c5f45c863dce8bf957e3ff37c7c3a  fs25049-work/erdos142-folded-seam-25049/lean/CheckInteger.lean
d726a31cdca9559a74b6fc2da209f8c70cbac0452c17249737b5990283619dc9  fs25049-work/erdos142-folded-seam-25049/lean/CheckOdd.lean
192d3e62d2c47e11a6c6b6fc9685adc3c3a96baba49197bdafd2ba686e1048c7  fs25049-work/erdos142-folded-seam-25049/lean/CheckPrimitive.lean
734eea3b89e3c41823ec172e69fe6ef903792d48bdbff833c5510acaa884f5c8  fs25049-work/erdos142-folded-seam-25049/lean/CheckRelease.lean
310dea886cc165114196fbcf727b8d405b2255c5efe7468cc109f7e17bb55ede  fs25049-work/erdos142-folded-seam-25049/lean/Cut.lean
6808661a850015843fd6bc32d58ed3eac37be7706b280f24d86e83f98fd70a56  fs25049-work/erdos142-folded-seam-25049/lean/Envelope.lean
15303c8aed9a93928a797e1904741dec0468421d87cabb008cfb55fedfef118e  fs25049-work/erdos142-folded-seam-25049/lean/FoldAll.lean
d2c4269c4d36e86c65b55a7f6be8aa6df9582f99fb4c6727a175f8f66643f393  fs25049-work/erdos142-folded-seam-25049/lean/FoldAverage.lean
aa05fabc431175ddf9b7d7efc468f08b788a6c307ce49930964180658d4789e9  fs25049-work/erdos142-folded-seam-25049/lean/FoldGate.lean
c9516e32e0a0837a186609b8c55822f8667343f81e051d7501c8968bb701d2b2  fs25049-work/erdos142-folded-seam-25049/lean/FoldGrid.lean
adb080735a5fb0c5d4ba56922608674c346dce4eadc829aabe5b65b8a7493e36  fs25049-work/erdos142-folded-seam-25049/lean/FoldMixed.lean
2474af839d326628af4e9449154cf37d00749360bbc955d62373c7d5287710c8  fs25049-work/erdos142-folded-seam-25049/lean/FoldPrimitive.lean
95fe2d3eecf1f4f6abaa7d2ad956dff09653c135c2567372c9e00ba02da3fd6b  fs25049-work/erdos142-folded-seam-25049/lean/FoldScale.lean
d40dbc23073cdbb826ae71a988cf615baa0c6575bf4d0900d72aa63ff2c0f7ca  fs25049-work/erdos142-folded-seam-25049/lean/FoldScore.lean
871084d09f577d32d190f75a4ff5446293ced8b7d3bd072622bdc5d65a3d7d56  fs25049-work/erdos142-folded-seam-25049/lean/FoldShear.lean
a34679247cc0d41d326a93c691c2d6cfce7c161fcb00d95b2a93a6b04370e72f  fs25049-work/erdos142-folded-seam-25049/lean/FoldSigned.lean
03c18b935c2309b8c66fe8033ca388fa4a090c56e5ac1eec5dfaecc75daf3366  fs25049-work/erdos142-folded-seam-25049/lean/HeightBins.lean
7a359714096838a0566c1504bdcaa6a8e26f34a5662874b05ce6c9a42c40b326  fs25049-work/erdos142-folded-seam-25049/lean/LeastColumn.lean
fd1e604b2f06a813aa1286addaf88cc28226cdb2e6fa79c69303bf31e49ad84d  fs25049-work/erdos142-folded-seam-25049/lean/OddTransfer.lean
f700840e6e3451c04f962afbc092c9ad95a11e4b0adf25858195c1a2aae678f7  fs25049-work/erdos142-folded-seam-25049/lean/Transfer.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  fs25049-work/erdos142-folded-seam-25049/lean/lean-toolchain
9df8b3cdf69c72b6a1dbd75fc31f8ee23b48217ba89a8d66812ef4ff31a0ee93  fs25049-work/erdos142-folded-seam-25049/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  fs25049-work/erdos142-folded-seam-25049/negative-config.json
bcc0fddabafb0e0c49b088e472ff6b380ae8a83a01fb26dcacbe21d39b28d45c  fs25049-work/erdos142-folded-seam-25049/replay-exact.sh
22dec01720f8de2dc96ace727710e0258c6972dea0331e95b70db72849baf6f0  fs25049-work/erdos142-folded-seam-25049/replay-lean.sh
0eba0a998244f47db4b85f1272e653bdea967a4df4224c1745093cfccd5afecd  inspect_export.py
941ecde7ab370d2f13739cc3513eb44502ad1522b240f815640359bfdf91ded1  large_stack.py
c91a3c25184050c99eaae790d8f8b7cff79787558a4cc64940ca2404fb86898c  logs/kernel-test-surplus.txt
cd9050d4da1d20b6a12f9a89ade78813dd9d9ee0ed0ef4a9ddc80332807e45e6  logs/kernel-test.txt
c55c5efd185358e5d2329016aeefed7750c43059b30ce76563cab6cb8962a58d  logs/kernel-test128.txt
55f045ca7a206be0abce275ae7a364099420b9b28fe3c1f62f2a7e0dd573cb6d  logs/kernel-test8.txt
1f3b6260f0253a872eb78ca95d3d9bb365c10a4e8a96e2fd8ae06f4a1badcb2d  logs/p1.txt
5aec7b2c14aacd1dc6b48f6392981d0564dd82decf1c5abc99c758f8fc7880d6  logs/p2.txt
957ce420a2441e2b83eef2a43bd625b14d2f246f4ab638a9bec631436685d2e9  logs/rectangle-16384.tsv
86f34f94186a3852b4a406dab70a360d39d6eda965ec6e1e21e7c6fd932f5956  logs/rectangle-4096.tsv
d6edad82b42837f2aeba18e2f49d1d3799584b84b9e4e401f7172063d47148e2  logs/rectangle-8192.tsv
bf863f81d875aecf55ceaac23a38ecd0599e750439e8858048e5a5bf6f872aec  logs/seam-certificate.json
db57582282cd1360a15d9446c51f02abb7e56cd932284747573da27c5789db8f  rectangles.py
8fb233fd88c8f7aa498ba765f5809770bb3c4c5355813738fda833aca0282276  replay/batch-0/endpoints.txt
08aea7bb1245fdc5c17ab29f27e5284c21c2ff89dd51e8b403947fb40bdefebd  replay/batch-0/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/batch-0/negative-config.json
a0bb4980e8479c144579bf900c722b9144493787f04ffab65785b426a8061589  replay/binary/endpoints.txt
030afa71b232dbf94032e58d038af6ad16cd0a153db15f88017efda396330e7d  replay/binary/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/binary/negative-config.json
5aee83c778954e802d29e46152fe870de0cce0704aeab4602f9f1f0b4cac4a0e  replay/final/endpoints.txt
97bd5e9711bf8524846498e8e5b1161ae42fc1d61129dbc9b8c25dea705e2aeb  replay/final/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/final/negative-config.json
03bb9cf2d0ac16a1a6a8e040474daba0cc633dc1a75f151c548de92ab983f5d2  replay/general/endpoints.txt
317af783514c453817707ccdaf1294b9a860d5bc9a968953b7ba51efed411a3b  replay/general/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/general/negative-config.json
d702496015bb9653fedb72b07de24f05b53e3a943c3a97bbbe1b6093c27d7be3  replay/local/endpoints.txt
90e01c58ecce5dd95116ac9ecac4ce02d7e2c5e56d03af4f1dd9a01c0c2a0918  replay/local/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/local/negative-config.json
cb28e189f0d7692048310e41f9864452704c56032c2d57d6e862c13b5a71754d  replay/main/endpoints.txt
9df8b3cdf69c72b6a1dbd75fc31f8ee23b48217ba89a8d66812ef4ff31a0ee93  replay/main/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/main/negative-config.json
c15c28d07e67357d971de466da1524f915223ba3b5658758e753fecb1b44025a  replay/proto/endpoints.txt
41116351341793199756604a0566491bdb1ddcad328f00ebe4b05330085a2cb4  replay/proto/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/proto/negative-config.json
2d71f6c7407b462c3da760c770fa7e4a903a7544248c8de99eb7a0d1238068ec  replay/theorems/endpoints.txt
6080f7fa2fd1fd7d83e26847673e81132f54d64f56112d60e5c28a0c18df4f22  replay/theorems/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/theorems/negative-config.json
85025ea11adadfa89d35be0235a47e9a319b45ebcacb84e42e1a01ae59ee8859  replay/theorems/single-config.json
a1cdca2ec0bc69d8bb088289a4694950ca246cf29fec5c3593a18ec0b0350be0  replay/unconditional/endpoints.txt
6080f7fa2fd1fd7d83e26847673e81132f54d64f56112d60e5c28a0c18df4f22  replay/unconditional/named-config.json
4820a2bdf227eba662afc5564f768affd55ece99c817694afe2df3319b928e85  replay/unconditional/negative-config.json
04c30b62e95d6b7c963dac9cbe8c9611ac5c95c1f6b35f2d61b328cd96d29717  rerun.py
2e02c0a82343f37659f7d8703382f42434477ab90f002767ae2a3d4acef19fb6  retain_controls.py
d1085dbe37479bfb853049894482db600758028c082871217d63673da95d3b03  short.py
69a8c5c8775773c66120386c7dd5287c1a3e95537f3d239e6c90e920277e5aa3  stack_gib.py
a20d7513e0cac6c47b55979eb39380cf21e00c431fa2553c0001771f1392abd6  verify_family.py
644bb54b0b1043a481d09b25673ddd597527651f603eb3bf5048abe87c6bc089  verify_final.py
9102e47b37d5976849b6096003cf999b1a0bbde6e033decb31a5e630abbb00d7  write_report.py
```

</details>
