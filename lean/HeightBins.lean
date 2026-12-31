module
public import Std

@[expose] public section

/-
Exact integer height-bin transfer and finite averaging.
Standalone Init/Std; independent of the odd-base witness mechanism.
The witness hypothesis must be proved by the caller; no global 4c claim.
-/

namespace C4cHeight

/-- Euclidean floor layer, using a positive integer width. -/
def bin (w h : Int) : Int := h / w

/-- Two heights in a common floor bin differ by strictly less than its width.
This includes negative heights, via Euclidean remainders. -/
theorem same_bin_difference (w x y : Int) (hw : 0 < w)
    (h : bin w x = bin w y) :
    -w < x - y ∧ x - y < w := by
  unfold bin at h
  have hx := Int.ediv_mul_add_emod x w
  have hy := Int.ediv_mul_add_emod y w
  rw [h] at hx
  have hx0 := Int.emod_nonneg x (by omega : w ≠ 0)
  have hy0 := Int.emod_nonneg y (by omega : w ≠ 0)
  have hxw := Int.emod_lt_of_pos x hw
  have hyw := Int.emod_lt_of_pos y hw
  omega

/-- If all three heights lie in the same floor bin, the signed second
difference has absolute magnitude strictly below twice the width. -/
theorem same_bin_second_difference (w x y z : Int) (hw : 0 < w)
    (hxy : bin w x = bin w y) (hzy : bin w z = bin w y) :
    -(2 * w) < x + z - 2 * y ∧ x + z - 2 * y < 2 * w := by
  have h1 := same_bin_difference w x y hw hxy
  have h2 := same_bin_difference w z y hw hzy
  omega

/-- Signed, division-free formulation of a defect of magnitude at least 2w. -/
def largeDefect (w x y z : Int) : Prop :=
  2 * w ≤ x + z - 2 * y ∨ x + z - 2 * y ≤ -(2 * w)

theorem same_bin_excludes_large_defect (w x y z : Int) (hw : 0 < w)
    (hxy : bin w x = bin w y) (hzy : bin w z = bin w y) :
    ¬ largeDefect w x y z := by
  have h := same_bin_second_difference w x y z hw hxy hzy
  unfold largeDefect
  omega

/-- No proper ordinary three-term AP; endpoints need not be ordered. -/
def APFree (S : Int → Prop) : Prop :=
  ∀ x y z : Int, S x → S y → S z → x + z = 2 * y → x = z

/-- The layer of a given parent predicate, with exact integer score. -/
def heightLayer (S : Int → Prop) (H : Int → Int) (w b x : Int) : Prop :=
  S x ∧ bin w (H x) = b

/-- Transfer from any certified large-defect witness on proper APs in a parent.
No claim is made here that a particular score H supplies that witness. -/
theorem height_layer_ap_free (S : Int → Prop) (H : Int → Int)
    (w b : Int) (hw : 0 < w)
    (hWitness : ∀ x y z : Int, S x → S y → S z →
      x + z = 2 * y → x ≠ z → largeDefect w (H x) (H y) (H z)) :
    APFree (heightLayer S H w b) := by
  intro x y z hx hy hz hap
  by_cases he : x = z
  · exact he
  · have hd := hWitness x y z hx.1 hy.1 hz.1 hap he
    have hxy : bin w (H x) = bin w (H y) := hx.2.trans hy.2.symm
    have hzy : bin w (H z) = bin w (H y) := hz.2.trans hy.2.symm
    exact False.elim (same_bin_excludes_large_defect w (H x) (H y) (H z) hw hxy hzy hd)

/-- More general indexed witness interface: a finite witness need only produce a
large score defect for the actual AP. The witness index is not assumed fixed. -/
theorem height_layer_ap_free_indexed (S : Int → Prop) (H : Int → Int)
    (w b : Int) (hw : 0 < w) (D : Nat) (Good : Int → Int → Int → Nat → Prop)
    (hExists : ∀ x y z : Int, S x → S y → S z →
      x + z = 2 * y → x ≠ z → ∃ j : Nat, j ≤ D ∧ Good x y z j)
    (hLower : ∀ x y z : Int, ∀ j : Nat, j ≤ D → Good x y z j →
      largeDefect w (H x) (H y) (H z)) :
    APFree (heightLayer S H w b) := by
  apply height_layer_ap_free S H w b hw
  intro x y z hx hy hz hap hp
  obtain ⟨j, hj, hg⟩ := hExists x y z hx hy hz hap hp
  exact hLower x y z j hj hg

/-- Explicit multiplicity of a label in a finite list of integer labels. -/
def countBin (b : Int) : List Int → Nat
  | [] => 0
  | x :: xs => if x = b then countBin b xs + 1 else countBin b xs

/-- Sum of label counts over the supplied bin list, allowing repeated labels. -/
def totalCounts : List Int → List Int → Nat
  | [], _ => 0
  | b :: bs, xs => countBin b xs + totalCounts bs xs

theorem totalCounts_cons_mono (bs xs : List Int) (x : Int) :
    totalCounts bs xs ≤ totalCounts bs (x :: xs) := by
  induction bs with
  | nil => simp [totalCounts]
  | cons b bs ih =>
    simp only [totalCounts, countBin]
    split <;> omega

theorem totalCounts_cons_covered (bs xs : List Int) (x : Int) (hx : x ∈ bs) :
    totalCounts bs xs + 1 ≤ totalCounts bs (x :: xs) := by
  induction bs with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [totalCounts, countBin]
    rcases List.mem_cons.mp hx with he | ht
    · subst b
      have hm := totalCounts_cons_mono bs xs x
      simp <;> omega
    · have hi := ih ht
      split <;> omega

/-- Every occurrence in xs is accounted for at least once when labels cover xs. -/
theorem covered_length_le_total (bs xs : List Int)
    (h : ∀ x : Int, x ∈ xs → x ∈ bs) :
    xs.length ≤ totalCounts bs xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ bs := h x (by simp)
    have hxs : ∀ y : Int, y ∈ xs → y ∈ bs := by
      intro y hy
      exact h y (List.mem_cons.mpr (Or.inr hy))
    have h0 := ih hxs
    have h1 := totalCounts_cons_covered bs xs x hx
    simp only [List.length_cons]
    omega

/-- If each bin count is at most cap, the total count is at most
(number of supplied bins) times cap. -/
theorem totalCounts_le_cap (bs xs : List Int) (cap : Nat)
    (h : ∀ b : Int, b ∈ bs → countBin b xs ≤ cap) :
    totalCounts bs xs ≤ bs.length * cap := by
  induction bs with
  | nil => simp [totalCounts]
  | cons b bs ih =>
    have h0 := h b (by simp)
    have htail : ∀ q : Int, q ∈ bs → countBin q xs ≤ cap := by
      intro q hq
      exact h q (List.mem_cons.mpr (Or.inr hq))
    have h1 := ih htail
    simp only [totalCounts, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A nonempty finite list of labels contains a label attaining a maximum. -/
theorem exists_max_count (bs xs : List Int) (hn : bs ≠ []) :
    ∃ b : Int, b ∈ bs ∧ ∀ q : Int, q ∈ bs → countBin q xs ≤ countBin b xs := by
  induction bs with
  | nil => exact False.elim (hn rfl)
  | cons b bs ih =>
    by_cases ht : bs = []
    · subst bs
      refine ⟨b, by simp, ?_⟩
      intro q hq
      simp at hq
      subst q
      exact Nat.le_refl _
    · obtain ⟨c, hc, hm⟩ := ih ht
      by_cases hb : countBin b xs ≤ countBin c xs
      · refine ⟨c, List.mem_cons.mpr (Or.inr hc), ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with he | htail
        · subst q
          exact hb
        · exact hm q htail
      · refine ⟨b, by simp, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with he | htail
        · subst q
          exact Nat.le_refl _
        · have h0 := hm q htail
          omega

/-- Exact pigeonhole inequality in division-free form.
For nonempty labels bs covering all entries of xs, some counted bin has
multiplicity at least xs.length / bs.length (rounded up in the usual sense). -/
theorem finite_bin_average (bs xs : List Int) (hn : bs ≠ [])
    (hCover : ∀ x : Int, x ∈ xs → x ∈ bs) :
    ∃ b : Int, b ∈ bs ∧ xs.length ≤ bs.length * countBin b xs := by
  obtain ⟨b, hb, hm⟩ := exists_max_count bs xs hn
  have h0 := covered_length_le_total bs xs hCover
  have h1 := totalCounts_le_cap bs xs (countBin b xs) hm
  exact ⟨b, hb, Nat.le_trans h0 h1⟩

/-- Convert counted labels back to the actual selected list of points. -/
theorem count_bin_map_filter (xs : List Int) (H : Int → Int) (w b : Int) :
    countBin b (xs.map (fun x => bin w (H x))) =
      (xs.filter (fun x => decide (bin w (H x) = b))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : bin w (H x) = b <;> simp [countBin, h, ih]

/-- Direct height-layer averaging. This counts occurrences; for a nodup
enumeration of distinct points, they are cardinalities of the layers. -/
theorem height_bin_average (xs bs : List Int) (H : Int → Int) (w : Int)
    (hn : bs ≠ []) (hCover : ∀ x : Int, x ∈ xs → bin w (H x) ∈ bs) :
    ∃ b : Int, b ∈ bs ∧
      xs.length ≤ bs.length * (xs.filter (fun x => decide (bin w (H x) = b))).length := by
  have hc : ∀ y : Int, y ∈ xs.map (fun x => bin w (H x)) → y ∈ bs := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    rw [← hxy]
    exact hCover x hx
  obtain ⟨b, hb, h⟩ := finite_bin_average bs (xs.map (fun x => bin w (H x))) hn hc
  rw [List.length_map, count_bin_map_filter xs H w b] at h
  exact ⟨b, hb, h⟩

#print axioms same_bin_difference
#print axioms same_bin_second_difference
#print axioms same_bin_excludes_large_defect
#print axioms height_layer_ap_free
#print axioms height_layer_ap_free_indexed
#print axioms totalCounts_cons_mono
#print axioms totalCounts_cons_covered
#print axioms covered_length_le_total
#print axioms totalCounts_le_cap
#print axioms exists_max_count
#print axioms finite_bin_average
#print axioms count_bin_map_filter
#print axioms height_bin_average

end C4cHeight
