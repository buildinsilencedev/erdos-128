import Extension15
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

theorem scalar113 (β F q d : ℝ) (bn : 0≤β) (bc : β≤3/80) (fn : 0≤F)
    (qn : 0≤q) (qc : q≤β) (du : d≤1/2)
    (neg : d≤0 → q+4*β*(-d+d^2)≤F)
    (pos : 0≤d → q≤F+psi d) :
    let g := F-4*β*(4*q-d)
    4*β*d^2≤g ∧ 4*q≤|d|+10*g := by
  dsimp only
  rcases le_total d 0 with h|h
  · rw [abs_of_nonpos h]
    constructor <;>linarith only [neg h,h,qn,mul_le_mul_of_nonneg_right bc qn,mul_nonneg bn (sq_nonneg d)]
  rw [abs_of_nonneg h]
  have a : 4*q-d+d^2≤4*F := by
    rcases le_total d (1/4) with t|t
    · have e := pos h
      unfold psi at e
      rcases max_choice (1/8-d) 0 with g|g
      · rw [g] at e;nlinarith
      rw [g] at e
      have f := le_max_left (1/8-d) 0
      nlinarith
    nlinarith [mul_nonneg (show 0≤d-1/4 by linarith) (show 0≤3/4-d by linarith)]
  have b : 4*β*d^2≤F-4*β*(4*q-d) := by
    linarith only [mul_le_mul_of_nonneg_left a bn,mul_le_mul_of_nonneg_right bc fn,fn]
  refine ⟨b,?_⟩
  rcases le_total d (4*q) with e|e
  · linarith only [a,sq_nonneg d,mul_le_mul_of_nonneg_right bc (sub_nonneg.mpr e)]
  linarith only [e,b,mul_nonneg bn (sq_nonneg d)]

theorem en {x y : V → ℝ} (G : Graph V) (nx : 0≤x) (ny : 0≤y) :
    0≤E G x y := sum_nonneg fun i _ => mul_nonneg (nx i) (D0 G ny i)
theorem qnon {x : V → ℝ} (G : Graph V) (nx : 0≤x) :
    0≤Q G x := div_nonneg (en G nx nx) (by norm_num)

theorem touched (G : Graph V) (S H : V → ℝ) :
    Q G S-Q G (S-H)=E G H S-Q G H ∧
    Q G S-Q G (S-H)=Q G H+E G H (S-H) := by
  rw [Qsub,Esymm G S H,Esymm G H (S-H),Esub,Esymm G S H]
  unfold Q
  constructor <;>ring

theorem pressure113 (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (_cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y)
    (H K : V → ℝ) (nh : 0≤H) (ch : H≤S) (nk : 0≤K) (ck : K≤w-S) :
    let q := Q G S-Q G (S-H)
    let d := M H-M K
    let g := E G (S-H) K+Q G K-4*Q G S*(4*q-d)
    4*Q G S*d^2≤g ∧ 4*q≤|d|+10*g := by
  let y := S-H+K
  let d := M H-M K
  have nr : 0≤S-H := fun i => sub_nonneg.mpr (ch i)
  have ny : 0≤y := fun i => add_nonneg (nr i) (nk i)
  have cy : y≤w := by
    intro i
    have e := ck i
    simp only [y,Pi.add_apply,Pi.sub_apply] at e ⊢
    linarith [show 0≤H i from nh i]
  have my : M y=1/2-d := by unfold y d;rw [Madd,Msub,ms];ring
  have ey : Q G y=Q G (S-H)+E G (S-H) K+Q G K := Qadd _ _ _
  obtain ⟨x,n,c,m,e⟩ := cap15 G mw nw
  have q := (touched G S H).2
  apply scalar113 _ _ _ d (qnon G ns) ((best x n c m).trans e)
    (add_nonneg (en G nr nk) (qnon G nk)) (by linarith [qnon G nh,en G nh nr])
    (by linarith [qnon G nr]) (by linarith [M0 ny])
  · intro dn
    let t := 1-2*d
    have tp : 0<t := by unfold t;linarith
    obtain ⟨a,b⟩ := scale01 ny (by positivity : (0:ℝ)≤1/t)
      ((div_le_iff₀ tp).mpr (by unfold t;linarith))
    have g := best _ a (b.trans cy) (by rw [Mscale,my,show 1/2-d=t/2 by unfold t;ring];field_simp)
    rw [Qscale] at g
    have l : Q G S*t^2≤Q G y := by field_simp at g;linarith
    unfold t at l
    linarith only [ey,l]
  intro dp
  obtain ⟨z,h,i,j,k⟩ := extensionD1 G mw ny cy (by linarith)
  rw [my,show 1/2-(1/2-d)=d by ring] at k
  linarith only [best z h i j,k,ey]

end AuditXV
