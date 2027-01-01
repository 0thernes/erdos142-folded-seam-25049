# Nanoda coverage for the Family J export

Written 31 Dec 2026, about 3:20 PM PST. Export: `build/replay/bundle.ndjson`, sha256 `2ad6cd9a7331a633529ab798a586d181909b6440b6e4e27bb08b8259426cfa29`, 57,596,219 bytes. It contains 7,307 declarations and was produced by `leanexport FamilyJ -- familyJ everyLength eventual`.

## Result

**The full nanoda check did not complete, on the box or on the MSI.** familyJ, everyLength and eventual have not been accepted by nanoda. Lean's own kernel checker did accept this export earlier (`leanchecker --from-export`: "Lean default kernel accepts the solution").

## Box subset runs (Linux nanoda 0.4.19)

Absolute runs, with no admitted axioms, are in `build/replay2/`. Runs that admitted already-checked theorems as axioms are in `build/replay3/`.

- Absolute PASS runs cover **6,614 of 7,307** declarations.
- Relative PASS runs raise that to **7,181 of 7,307**. In a relative run, every theorem already accepted by an absolute nanoda PASS, and byte-for-byte identical in type and value to the full export (checked by canonical hashing, 4,176 theorems, 0 mismatches), was rewritten as an axiom with the same name and type and added to the permitted list. Lean theorems are opaque, so later declarations only use their statements. A relative PASS therefore checks the remaining declarations **relative to already-checked dependencies**. It is not an independent check of the admitted theorems.
- Still unchecked after both: **126** declarations (118 theorems, of which 70 are private, and 8 definitions).

Relative runs that passed: rel-group-FoldPayCheck-1, rel-group-FoldPayCheck-2, rel-group-FoldPayCheck, rel-extra-FoldSpline.certified, rel-extra-FoldConcave.interior, rel-extra-FoldCharges.low0, rel-extra-FoldCharges.charge_first, rel-extra-FoldPenalty.all, rel-group-FoldBranch, rel-group-FoldCurve, rel-group-FoldFunding, rel-group-FoldOuter-1.

Relative runs that ran out of memory, each hitting the 9 GiB address-space cap while failing a single allocation of about 6.7 GB, at about 9.4 GB peak RSS: rel-full, rel-FoldCount.block, rel-FoldDiscrepancy.discrepancy, rel-FoldLocal.ordinary_row, rel-extra-FoldIntegral.lower_mass, rel-FoldFinish.outer, rel-FoldFinish.angular_paid, rel-group-FoldCharges, rel-group-FoldIntegral, rel-group-FoldDiscrepancy, rel-remaining-independent.

Public theorems still unchecked (48):
Bool.true_eq_false, FamilyJ.family_of_rows, FoldBand.band_lower, FoldBranch.direct, FoldBranch.forced, FoldBranch.ordinary_lower, FoldBranch.piece_lower, FoldBranch.reflected, FoldBranch.restrict_row, FoldBranch.safe_split, FoldCharges.charge_last, FoldCharges.charge_middle, FoldCharges.high_range, FoldCharges.low1, FoldCount.base_step, FoldCount.block, FoldCount.initial, FoldCount.last, FoldCount.row_window, FoldCount.three, FoldCount.two, FoldCurve.constant, FoldDiscrepancy.discrepancy, FoldDiscrepancy.interval, FoldFinish.angular_paid, FoldFinish.outer, FoldFinish.rows, FoldFunding.fund, FoldIntegral.angular_row, FoldIntegral.lower_mass, FoldIntegral.sheet_lower, FoldLocal.ordinary_row, FoldOrdinary.from_cells, FoldOuter.restricted_row, FoldPenalty.post, FoldPieces.extra, FoldPieces.hi, FoldPieces.high_both, FoldPieces.lo, FoldPieces.low_false, FoldPieces.low_true, FoldPieces.post_d, FoldPieces.pre_d, FoldPieces.pre_sw, Lean.Grind.Bool.ne_of_eq_false_of_eq_true, eventual, everyLength, familyJ.

Missing definitions: FoldDiscrepancy.mesh, FoldFunding.fee, FoldIntegral.mass, FoldPieces.lowX, FoldPieces.m0, FoldPieces.m1, FoldPieces.me, FoldPieces.mh.

## Full export on the MSI

All files are in `E:\Workspaces\Family-J-Lean-20261231\nanoda-full\`. The export was copied as gzip and decompressed there. Its sha256 on the MSI is `2ad6cd9a7331a633529ab798a586d181909b6440b6e4e27bb08b8259426cfa29`, the same as on the box. The config allows only propext, Classical.choice and Quot.sound, sets unpermitted_axiom_hard_error to true and num_threads to 1, and pretty-prints familyJ, everyLength and eventual.

1. **WSL Ubuntu, box Linux nanoda_bin (sha256 cbf13950…): OOM / stopped.** WSL is limited to 16 GB (`.wslconfig` memory=16GB) plus 4 GB swap. nanoda reached a peak RSS of 15,922,128 kB, used about 3.8 GB of swap, and sat in disk sleep with swap exhausted. I stopped it after 391.1 s (exit 143). It produced no output.
2. **Native Windows, stock nanoda_bin.exe 0.4.19 (sha256 de57d9dd…), copied from Dot's toolchain folder into our folder without modifying the original: ABORTED by the memory watch.** Peak working set was 24,476,549,120 bytes (22.80 GiB). The watch stopped it after 175.4 s, when free RAM fell to 5.87 GB, below the 6 GB floor. It produced no output, and `named-term.txt` is empty, so there are no nanoda pretty-printed statements.

Negative controls, both rejected as expected with exit code 1:
- WSL: `Error: export file declares unpermitted axiom "Classical.choice"`
- Windows: `Error: export file declares unpermitted axiom "Classical.choice"`

Logs on E:
- `full.status`, `full.memory.log`, `full.log`, `full.winmem.log` (WSL run)
- `full-win.win.status`, `full-win.winmem.log`, `full-win.win.log`, `full-win.win.err` (Windows run)
- `negative.status`, `negative.log`, `negative-win.win.status`, `negative-win.win.err`

The leftover box processes named in the request (relrun.py PID 1721555 and nanoda_bin PID 1748233) were already gone when I checked. Nothing was published or pushed, and nothing on the MSI was deleted outside the new folder. The transfer briefly staged files in `C:\Users\Alexa\nanoda-full-xfer-*`, and each was moved to E right away.


## Full export on the MSI with WSL temporarily raised to 36 GB

Run on 1 Jan 2027, about 7:25 AM Manila time (31 Dec 2026, 3:25 PM PST, which is the clock WSL uses). Alex approved raising WSL to 36 GB temporarily and putting it back to 16 GB afterwards.

- The original `C:\Users\Alexa\.wslconfig` existed. It was copied byte for byte to `E:\Workspaces\Family-J-Lean-20261231\nanoda-full\wslconfig.backup`, sha256 `90FE34682E3E8E70DD3B5F6CCB356E556F44EB3CE999FCA6C422D6EA8392C944`, 168 bytes, CRLF. It had `memory=16GB` set explicitly and no `swap=` line.
- Before the change, both Ubuntu and docker-desktop were Stopped, so no WSL job was interrupted. Only `memory=16GB` was changed to `memory=36GB`. After `wsl --shutdown`, MemTotal was 36,947,136 kB and SwapTotal was 9,437,184 kB.
- The export sha256 was still `2ad6cd9a7331a633529ab798a586d181909b6440b6e4e27bb08b8259426cfa29`. The same `run.sh full2 config.json` was used, with num_threads 1.
- Windows free RAM before the start was about 25.0 GB (26,249,364 kB), under the roughly 30 GB mark. The run went ahead anyway, as instructed.
- **Result: ABORTED by the Windows free-RAM watch. This is not a nanoda verdict.** The watch (`watch3.ps1`, 3 GB floor) stopped nanoda at 3:29:32 PM PST, when Windows free RAM fell to 2.64 GB and vmmemWSL was at 25.21 GB. rc=143 (SIGTERM), runtime 255.5 s, peak RSS (VmHWM) 24,293,860 kB, about 23.2 GiB. Swap was untouched (SwapFree stayed at 9,437,184 kB). WSL still had about 11.6 GB available when the run was stopped, so nanoda had not hit the WSL memory limit. It was stopped because Windows as a whole was running out of free RAM.
- `full2.log` is empty, so there is no nanoda output line. `named-term.txt` is still empty (0 bytes, sha256 e3b0c442…), so there are no nanoda pretty-printed statements for familyJ, everyLength or eventual.
- **Restored:** the backup was copied back byte for byte. `C:\Users\Alexa\.wslconfig` sha256 is again `90FE34682E3E8E70DD3B5F6CCB356E556F44EB3CE999FCA6C422D6EA8392C944`, with `memory=16GB`. After `wsl --shutdown`, MemTotal was 16,377,028 kB and SwapTotal was 4,194,304 kB.

Logs: `E:\Workspaces\Family-J-Lean-20261231\nanoda-full\full2.status`, `full2.memory.log`, `full2.log`, `full2.winmem.log`, `watch3.ps1`, `wslconfig.backup`, `named-term.txt`.

The full nanoda check is still incomplete. The earlier coverage stands: 7,181 of 7,307 declarations checked, 126 still unchecked, including familyJ, everyLength and eventual.
