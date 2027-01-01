import Init
namespace CenterXI
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
def flag0 (x : Nat) : Int := if x=4 then -362 else if x=5 then 362 else 0
def flag1 (x : Nat) : Int := if x=1 then -362 else if x=2 then 362 else 0
def flag2 (x : Nat) : Int := if x=1 then -316 else if x=2 then 316 else if x=4 then 177 else if x=5 then -177 else 0
def flag3 (x : Nat) : Int := if x=1 then -162 else if x=2 then -162 else if x=3 then -324 else if x=4 then 324 else 0
def flag4 (x : Nat) : Int := if x=1 then 458 else if x=2 then -229 else 0
def flag5 (x : Nat) : Int := if x=1 then 181 else if x=2 then 181 else if x=3 then -362 else if x=4 then -181 else if x=5 then -181 else 0
def flag6 (x : Nat) : Int := if x=1 then 57 else if x=2 then 57 else if x=3 then -218 else if x=4 then 57 else if x=5 then -218 else if x=6 then -218 else if x=7 then 331 else 0
def flag7 (x : Nat) : Int := if x=1 then 54 else if x=2 then 54 else if x=3 then -215 else if x=4 then 54 else if x=5 then -215 else if x=6 then -215 else if x=7 then 339 else 0
def flag8 (x : Nat) : Int := if x=1 then -56 else if x=2 then -56 else if x=3 then -328 else if x=4 then 272 else if x=5 then 272 else 0
def flag9 (x : Nat) : Int := if x=0 then 301 else if x=1 then 31 else if x=2 then 31 else if x=3 then -305 else if x=4 then -277 else 0
def residual (a b c d e f g h i j : Bool) : Int :=
  let a := a.toNat
  let b := b.toNat
  let c := c.toNat
  let d := d.toNat
  let e := e.toNat
  let f := f.toNat
  let g := g.toNat
  let h := h.toNat
  let i := i.toNat
  let j := j.toNat
  let l0 := 2*(a+b)+e
  let r0 := 2*(c+d)+j
  let l1 := c+2*f+4*h
  let r1 := d+2*g+4*i
  let l2 := c+2*f+3*h
  let r2 := d+2*g+3*i
  let l3 := 4*c+f+2*h
  let r3 := 4*d+g+2*i
  (if a*e=1 then (158400000000 : Int)-1000000000000*Int.ofNat (h*(1-c)) else 0 : Int)
  - (if a+2*b+4*e=1 then 3622682*flag0 l2*flag0 r2 else 0)
  - (if a+2*b+4*e=3 then 2026921*flag1 l3*flag1 r3 else 0)
  - (if a+2*b+4*e=1 then 1395129*flag2 l2*flag2 r2 else 0)
  - (if a+2*b+4*e=3 then 939051*flag3 l3*flag3 r3 else 0)
  - (278926*flag4 l0*flag4 r0)
  - (if a+2*b+4*e=1 then 2156378*flag5 l2*flag5 r2 else 0)
  - (if a+2*b+4*e=0 then 868770*flag6 l1*flag6 r1 else 0)
  - (if a+2*b+4*e=0 then 2376131*flag7 l1*flag7 r1 else 0)
  - (if a+2*b+4*e=1 then 4286863*flag8 l2*flag8 r2 else 0)
  - (if a+2*b+4*e=3 then 779626*flag9 l3*flag9 r3 else 0)
abbrev Mask := Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Int
def addM (F G : Mask) (a b c d e f g h i j : Bool) := F a b c d e f g h i j + G a b c d e f g h i j
def flip0 (F : Mask) (a b c d e f g h i j : Bool) := F a e f g b c d h i j
def flip1 (F : Mask) (a b c d e f g h i j : Bool) := F b a c d e h i f g j
def flip2 (F : Mask) (a b c d e f g h i j : Bool) := F a c b d f e g h j i
def flip3 (F : Mask) (a b c d e f g h i j : Bool) := F a b d c e g f i h j
def symOp2 (F : Mask) : Mask := (addM F (flip0 F))
def symOp3 (F : Mask) : Mask := (addM (addM F (flip1 F)) (flip0 (flip1 F)))
def symOp4 (F : Mask) : Mask := (addM (addM (addM F (flip2 F)) (flip1 (flip2 F))) (flip0 (flip1 (flip2 F))))
def symOp5 (F : Mask) : Mask := (addM (addM (addM (addM F (flip3 F)) (flip2 (flip3 F))) (flip1 (flip2 (flip3 F)))) (flip0 (flip1 (flip2 (flip3 F)))))
def sym5 : Mask := symOp5 (symOp4 (symOp3 (symOp2 residual)))
def triangle (a b c d e f g h i j : Bool) : Bool := (a && b && e) || (a && c && f) || (a && d && g) || (b && c && h) || (b && d && i) || (c && d && j) || (e && f && h) || (e && g && i) || (f && g && j) || (h && i && j)
def safe (a b c d e f g h i j : Bool) : Bool := triangle a b c d e f g h i j || decide (0 ≤ sym5 a b c d e f g h i j)
theorem maskCheck : ∀ a b c d e f g h i j : Bool, safe a b c d e f g h i j = true := by decide +kernel
end CenterXI
