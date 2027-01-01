module
public import FoldCell
@[expose] public section
namespace FoldCell
open FoldTable FoldProbe FoldTableOrd
def tr := buildSegTree buildBlocks.1 dummy
def top := probe tr 2 3
def test (b : SegBlock) := b.segs.all (cell tr top.2.2)
def part (i : Nat) := ((buildBlocks.1.drop i).take 6).all test
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem segment0 : part 0 = true := by decide +kernel
theorem segment6 : part 6 = true := by decide +kernel
theorem segment12 : part 12 = true := by decide +kernel
theorem segment18 : part 18 = true := by decide +kernel
theorem segment24 : part 24 = true := by decide +kernel
theorem segment30 : part 30 = true := by decide +kernel

theorem lift_slice (i : Nat) (h : part i = true)
    (hr : (buildBlocks.1.drop (i+6)).all test = true) :
    (buildBlocks.1.drop i).all test = true := by
  have aux (xs : List SegBlock) (a : (xs.take 6).all test = true)
      (b : (xs.drop 6).all test = true) : xs.all test = true := by
    have h : (xs.take 6 ++ xs.drop 6).all test = true := by rw [List.all_append,a,b]; rfl
    rw [List.take_append_drop] at h; exact h
  apply aux _ h
  rw [List.drop_drop]
  exact hr

theorem checked_cells : allCells buildBlocks.1 = true := by
  have h36 : (buildBlocks.1.drop 36).all test = true := by decide +kernel
  have h := lift_slice 0 segment0 (lift_slice 6 segment6 (lift_slice 12 segment12
    (lift_slice 18 segment18 (lift_slice 24 segment24 (lift_slice 30 segment30 h36)))))
  have ht : top.1 = true := by decide +kernel
  exact Bool.and_eq_true_iff.mpr ⟨ht, h⟩
end FoldCell
#print axioms FoldCell.checked_cells
