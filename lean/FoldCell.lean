module
public import FoldProbe

@[expose] public section
namespace FoldCell
open FoldTable FoldTableOrd FoldTableBridge FoldSpline FoldLookup FoldProbe FoldChart

inductive Reg where | neg | first | second | flat

def A (r : Reg) (t : Rat) : Rat :=
  match r with
  | .neg => 2/3 + (19/16)*t
  | .first | .second => 2/3 - (19/8)*t
  | .flat => -1/3

def W (r : Reg) (t : Rat) : Rat :=
  match r with
  | .neg | .first => -1/3 - t/6
  | .second => (19/16)*t - 5/6
  | .flat => -1/3

def L (v : Eval) (r : Reg) (a t : Rat) : Rat :=
  match r with
  | .neg => (v (A r a) 1 - v (W r t) 1)/2 + 19/32 * v (A r a) 0 * (t-a)
  | _ => (3*v (2/3) 1 - v (A r t) 1)/4 - v (W r t) 1/2

def allowed (r : Reg) (x y : Int) : Prop :=
  match r with
  | .neg => y ≤ 0
  | .first => 0 ≤ x ∧ y ≤ knot_tick
  | .second => knot_tick ≤ x ∧ y ≤ plat_tick
  | .flat => plat_tick ≤ x

def probeA (tr : SegTree) (r : Reg) (x t : Int) :=
  match r with
  | .neg => probe tr (57*x+32*E_tick) (48*E_tick)
  | .first | .second => probe tr (16*E_tick-57*t) (24*E_tick)
  | .flat => probe tr (-1) 3

def probeW (tr : SegTree) (r : Reg) (t : Int) :=
  match r with
  | .neg | .first => probe tr (-t-2*E_tick) (6*E_tick)
  | .second => probe tr (57*t-40*E_tick) (48*E_tick)
  | .flat => probe tr (-1) 3

def value (r : Reg) (x t : Int) (vc pa ua uw : Q) : Q :=
  match r with
  | .neg => rAdd (rMul (1,2) (rSub ua uw)) (rMul (19*(t-x),32*E_tick) pa)
  | _ => rSub (rMul (1,4) (rSub (rMul (3,1) vc) ua)) (rMul (1,2) uw)

def atEnd (tr : SegTree) (vc : Q) (r : Reg) (x t z : Int) : Bool :=
  let a := probeA tr r x t
  let w := probeW tr r t
  a.1 && w.1 && rLt (1,1000000)
    (rSub (value r x t vc a.2.1 a.2.2 w.2.2) (3629*z,6250*V_unit))

def ends (tr : SegTree) (vc : Q) (r : Reg) (s : Seg) : Bool :=
  atEnd tr vc r s.x0 s.x0 s.z0 && atEnd tr vc r s.x0 s.x1 s.z1

def cell (tr : SegTree) (vc : Q) (s : Seg) : Bool :=
  if decide (p_star_tick ≤ s.x0) then true
  else if decide (s.x1 ≤ 0) then ends tr vc .neg s
  else if decide (s.x1 ≤ knot_tick) then decide (0 ≤ s.x0) && ends tr vc .first s
  else if decide (s.x1 ≤ plat_tick) then decide (knot_tick ≤ s.x0) && ends tr vc .second s
  else decide (plat_tick ≤ s.x0) && ends tr vc .flat s

def allCells (bs : List SegBlock) : Bool :=
  let tr := buildSegTree bs dummy
  let v := probe tr 2 3
  v.1 && bs.all (fun b => b.segs.all (cell tr v.2.2))

end FoldCell
