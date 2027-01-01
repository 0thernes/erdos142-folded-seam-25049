module
public import FoldTable
public import FoldChart

@[expose] public section

/-! Fast single-pass kernel-checked 3,525-interval ordinary residual certificate
(R - W - lambda*P > 10^-6) and table structural invariants over FoldTable.buildBlocks. -/
namespace FoldTableOrd
open FoldTable

@[inline] def rAdd (a b : Q) : Q := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
@[inline] def rSub (a b : Q) : Q := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)
@[inline] def rMul (a b : Q) : Q := (a.1 * b.1, a.2 * b.2)
@[inline] def rLt (a b : Q) : Bool := decide (a.1 * b.2 < b.1 * a.2)

/-- Balanced binary search tree keyed by upper tick bound xMax. -/
inductive BTree (α : Type) where
  | leaf (xMax : Int) (val : α)
  | node (split : Int) (left right : BTree α)

def listToBTree {α : Type} (key : α → Int) (dflt : α) : Nat → List α → BTree α
  | _, [] => .leaf 0 dflt
  | _, [a] => .leaf (key a) a
  | 0, a :: _ => .leaf (key a) a
  | fuel + 1, xs =>
    let half := xs.length / 2
    let l := xs.take half
    let r := xs.drop half
    let splitKey := match l.getLast? with | some a => key a | none => 0
    .node splitKey (listToBTree key dflt fuel l) (listToBTree key dflt fuel r)

def lookupBTree {α : Type} (tn td : Int) : BTree α → α
  | .leaf _ v => v
  | .node sp l r =>
    if decide (tn * E_tick < sp * td) then lookupBTree tn td l else lookupBTree tn td r

abbrev SegTree := BTree (BTree Seg)

def stripTree : BTree (Int × BTree Seg) → SegTree
  | .leaf x p => .leaf x p.2
  | .node sp l r => .node sp (stripTree l) (stripTree r)

def buildSegTree (blks : List SegBlock) (endSeg : Seg) : SegTree :=
  let blkTrees := blks.map fun blk =>
    (blk.xMax, listToBTree (fun s => s.x1) endSeg 8 blk.segs)
  stripTree (listToBTree (fun p => p.1) (endSeg.x1, .leaf endSeg.x1 endSeg) 7 blkTrees)

def lookupSeg (st : SegTree) (endSeg : Seg) (maxX tn td : Int) : Seg :=
  if decide (tn * E_tick < maxX * td) then
    lookupBTree tn td (lookupBTree tn td st)
  else endSeg

def evalSeg0 (tn td : Int) (seg : Seg) : Q :=
  match seg with
  | ⟨x0, x1, z0, z1, _⟩ =>
    let w1 := tn * E_tick - x0 * td
    let dx := x1 - x0
    if w1 == 0 then (z0, V_unit)
    else (z0 * (td * dx) + (z1 - z0) * w1, td * dx * V_unit)

def evalSeg1 (tn td : Int) (seg : Seg) : Q :=
  match seg with
  | ⟨x0, x1, z0, z1, ⟨s1, _, _⟩⟩ =>
    let w1 := tn * E_tick - x0 * td
    let dx := x1 - x0
    let d := td * dx
    if w1 == 0 then (s1, 2 * E_tick * V_unit)
    else
      (s1 * (td * d) + w1 * (2 * z0 * d + (z1 - z0) * w1), 2 * E_tick * V_unit * td * d)

/-- Exact tick of p_star = 1016/2375: 1016 * 84474000 / 2375 = 36137088. -/
def p_star_tick : Int := 36137088
def knot_tick : Int := 31190400   -- 24/65 * E_tick
def plat_tick : Int := 35568000   -- 8/19 * E_tick
def x_min_tick : Int := -46460700 -- -11/20 * E_tick

def checkSeg (st : SegTree) (endSeg : Seg) (maxX : Int) (vcN vcD untN untD : Int) (seg : Seg) : Bool :=
  match seg with
  | ⟨x0, x1, z0, z1, _⟩ =>
    if decide (p_star_tick ≤ x0) then true
    else if decide (x0 < x1) then
      if decide (x0 < 0) then
        let mn := x0 + x1
        let md := 2 * E_tick
        match evalSeg1 (57 * mn + 32 * md) (48 * md) (lookupSeg st endSeg maxX (57 * mn + 32 * md) (48 * md)),
              evalSeg0 (57 * mn + 32 * md) (48 * md) (lookupSeg st endSeg maxX (57 * mn + 32 * md) (48 * md)) with
        | (rmN, rmD), (slN, slD) =>
          let checkEnd (tn zn dtN : Int) : Bool :=
            match evalSeg1 (-tn - 2 * E_tick) (6 * E_tick) (lookupSeg st endSeg maxX (-tn - 2 * E_tick) (6 * E_tick)) with
            | (wN, wD) =>
              let term1 := rMul (1, 2) (rSub (rmN, rmD) (wN, wD))
              let term2 := (19 * slN * dtN, 64 * slD * E_tick)
              let term3 := (3629 * zn, 6250 * V_unit)
              rLt (1, 1000000) (rSub (rAdd term1 term2) term3)
          checkEnd x0 z0 (x0 - x1) && checkEnd x1 z1 (x1 - x0)
      else
        let checkEnd (tn zn : Int) : Bool :=
          let rwDiff : Q :=
            if decide (65 * tn ≤ 24 * E_tick) then
              match evalSeg1 (16 * E_tick - 57 * tn) (24 * E_tick) (lookupSeg st endSeg maxX (16 * E_tick - 57 * tn) (24 * E_tick)),
                    evalSeg1 (-tn - 2 * E_tick) (6 * E_tick) (lookupSeg st endSeg maxX (-tn - 2 * E_tick) (6 * E_tick)) with
              | (rN, rD), (wN, wD) =>
                rSub (rSub (3 * vcN, 4 * vcD) (rN, 4 * rD)) (wN, 2 * wD)
            else if decide (19 * tn ≤ 8 * E_tick) then
              match evalSeg1 (16 * E_tick - 57 * tn) (24 * E_tick) (lookupSeg st endSeg maxX (16 * E_tick - 57 * tn) (24 * E_tick)),
                    evalSeg1 (57 * tn - 40 * E_tick) (48 * E_tick) (lookupSeg st endSeg maxX (57 * tn - 40 * E_tick) (48 * E_tick)) with
              | (rN, rD), (wN, wD) =>
                rSub (rSub (3 * vcN, 4 * vcD) (rN, 4 * rD)) (wN, 2 * wD)
            else
              rSub (3 * vcN, 4 * vcD) (3 * untN, 4 * untD)
          rLt (1, 1000000) (rSub rwDiff (3629 * zn, 6250 * V_unit))
        checkEnd x0 z0 && checkEnd x1 z1
    else decide (x0 = p_star_tick)

def checkSegs (st : SegTree) (endSeg : Seg) (maxX vcN vcD untN untD : Int) : List Seg → Bool
  | [] => true
  | s :: rest => checkSeg st endSeg maxX vcN vcD untN untD s && checkSegs st endSeg maxX vcN vcD untN untD rest

def checkBlocks (st : SegTree) (endSeg : Seg) (maxX vcN vcD untN untD : Int) : List SegBlock → Bool
  | [] => true
  | blk :: rest => checkSegs st endSeg maxX vcN vcD untN untD blk.segs && checkBlocks st endSeg maxX vcN vcD untN untD rest

/-- Check structural invariants of all segments:
    contiguous x, contiguous z except at p_star_tick, exact knots at 0, knot_tick, plat_tick, p_star_tick,
    and P = 1 for x >= p_star_tick. -/
def checkStructSegs (px pz : Int) (ps1 : Int) : List Seg → Option (Int × Int × Int)
  | [] => some (px, pz, ps1)
  | ⟨x0, x1, z0, z1, ⟨s1, _, _⟩⟩ :: rest =>
    let ok :=
      decide (x0 = px) && decide (z0 = pz) && decide (s1 = ps1) &&
      decide (x0 ≤ x1) && decide (z0 ≤ z1) && decide (0 < z0) && decide (z1 ≤ V_unit) &&
      (if decide (x0 = x1) then decide (x0 = p_star_tick) && decide (z1 = V_unit) else true) &&
      (if decide (p_star_tick ≤ x0) && decide (x0 < x1) then decide (z0 = V_unit) && decide (z1 = V_unit) else true) &&
      -- No segment strictly straddles 0, knot_tick, plat_tick, or p_star_tick
      !(decide (x0 < 0) && decide (0 < x1)) &&
      !(decide (x0 < knot_tick) && decide (knot_tick < x1)) &&
      !(decide (x0 < plat_tick) && decide (plat_tick < x1)) &&
      !(decide (x0 < p_star_tick) && decide (p_star_tick < x1))
    if ok then
      checkStructSegs x1 z1 (ps1 + (x1 - x0) * (z0 + z1)) rest
    else none

def checkStructBlocks (px pz ps1 : Int) : List SegBlock → Option (Int × Int × Int)
  | [] => some (px, pz, ps1)
  | blk :: rest =>
    match checkStructSegs px pz ps1 blk.segs with
    | none => none
    | some (ex, ez, es1) =>
      if decide (ex = blk.xMax) then checkStructBlocks ex ez es1 rest
      else none

def checkKnotStruct : Bool :=
  match buildBlocks with
  | (blks, fx, fz, fs) =>
    match checkStructBlocks x_min_tick 11958508214 0 blks with
    | none => false
    | some (ex, ez, es1) =>
      decide (ex = fx) && decide (fx = E_tick) &&
      decide (ez = fz) && decide (fz = V_unit) &&
      decide (es1 = fs.S1)

def checkAllOrd : Bool :=
  match buildBlocks with
  | (blks, fx, fz, fs) =>
    let endSeg : Seg := ⟨fx, fx + 1, fz, fz, fs⟩
    match buildSegTree blks endSeg with
    | st =>
      match evalSeg1 2 3 (lookupSeg st endSeg fx 2 3),
            evalSeg1 (-1) 3 (lookupSeg st endSeg fx (-1) 3) with
      | (vcN, vcD), (untN, untD) =>
        checkBlocks st endSeg fx vcN vcD untN untD blks

set_option maxRecDepth 200000 in
theorem knot_struct_ok : checkKnotStruct = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem ord_all_ok : checkAllOrd = true := by decide +kernel

#print axioms knot_struct_ok
#print axioms ord_all_ok

end FoldTableOrd
