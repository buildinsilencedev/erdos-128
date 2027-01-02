import Wall16
noncomputable section
namespace AuditXVIII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

def at18 (z : V) (a : ℝ) (i : V) := if z=i then a else 0
def box18 (W x : V → ℝ) := ∀ i,0≤x i ∧ x i≤W i
def cap18 (W q : V → ℝ) (z : V) := W+q-at18 z (mass q)
def tau18 (W q : V → ℝ) (z : V) (x : V → ℝ) := max (x z-(W z-mass q)) 0
def supports18 (A : V → V → ℝ) (W : V → ℝ) (l p h : ℝ) :=
    ∀ y,box18 W y → p≤Q A y+l*(h-mass y)
def tv18 (x y : V → ℝ) := (∑ i,|x i-y i|)/2

theorem pointB (A : V → V → ℝ) (z : V) (a : ℝ) (x : V → ℝ) :
    B A (at18 z a) x=a*T A x z := by simp [B,at18]
theorem pointQ (z : V) (diag : A z z=0) (a : ℝ) : Q A (at18 z a)=0 := by
  rw [Q,pointB];simp [T,at18,diag]
theorem pointMass (z : V) (a : ℝ) : mass (at18 z a)=a := by simp [mass,at18]

theorem safe18 (x q b : V → ℝ) (z : V) (hx : box18 W x) (hq : box18 q b)
    (qz : q z=0) (fit : mass q≤W z) :
    box18 (cap18 W q z) (x+b-at18 z (tau18 W q z x)) ∧
    0≤tau18 W q z x ∧ tau18 W q z x≤mass q := by
  have m : 0≤mass q := sum_nonneg fun i _ => (hq i).1.trans (hq i).2
  unfold tau18 cap18
  refine ⟨fun i => ?_,le_max_right _ _,max_le (by linarith [(hx z).2]) m⟩
  by_cases e : z=i
  · subst i
    simp only [Pi.add_apply,Pi.sub_apply,at18,↓reduceIte,qz]
    rw [max_def];split <;> constructor <;> linarith [(hx z).1,(hq z).1,(hq z).2]
  simp only [Pi.add_apply,Pi.sub_apply,at18,e,↓reduceIte,sub_zero]
  exact ⟨add_nonneg (hx i).1 (hq i).1,add_le_add (hx i).2 (hq i).2⟩

theorem R8 (s : ∀ i j,A i j=A j i) (x q b : V → ℝ) (z : V) (l p h : ℝ)
    (diag : A z z=0) (hx : box18 W x) (mx : mass x=h) (hq : box18 q b)
    (qz : q z=0) (fit : mass q≤W z) (miss : T A b z=0)
    (support : supports18 A (cap18 W q z) l p h) :
    l*mass b-B A b x-Q A b-tau18 W q z x*(l-T A x z)≤Q A x-p := by
  have d := support _ (safe18 x q b z hx hq qz fit).1
  rw [massSub16,massAdd16,pointMass,mx,diffQ s,qadd s,pointQ z diag,
    symmetry s (x+b) _,pointB,symmetry s x b] at d
  have e : T A (x+b) z=T A x z+T A b z := by simp [T,mul_add,sum_add_distrib]
  rw [e,miss] at d
  linarith

theorem E5 (s : ∀ i j,A i j=A j i) (x b : V → ℝ) (z : V) (l p h : ℝ)
    (diag : A z z=0) (price : T A x z=l) (miss : T A b z=0)
    (base : Q A x=p) (mx : mass x=h) :
    let K := x-b+at18 z (mass b)
    mass K=h ∧ T A K z=l ∧ Q A K-p=l*mass b-B A b x+Q A b ∧
      Q A K-p=l*mass b-B A b K-Q A b := by
  have a : T A (at18 z (mass b)) z=0 := by simp [at18,T,diag]
  have c : T A (x-b+at18 z (mass b)) z=l := by
    rw [show T A (x-b+at18 z (mass b)) z=T A x z-T A b z+T A (at18 z (mass b)) z by
      simp [T,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib],price,miss,a];ring
  have e : T A (x-b) z=l := by
    rw [show T A (x-b) z=T A x z-T A b z by simp [T,mul_sub,sum_sub_distrib],price,miss];ring
  dsimp only
  refine ⟨by rw [massAdd16,massSub16,pointMass,mx];ring,c,?_⟩
  rw [qadd s,diffQ s,base,pointQ z diag,symmetry s (x-b) _,pointB,e,symmetry s x b,
    badd,bsub16,symmetry s b (at18 _ _),pointB,miss,show B A b b=2*Q A b by unfold Q;ring]
  constructor <;> ring

theorem feasibleReturn (x q b : V → ℝ) (z : V) (hx : box18 (cap18 W q z) x)
    (hq : box18 q b) (qz : q z=0) (used : ∀ i,i≠z → 0≤x i-b i ∧ x i-b i≤W i) :
    box18 W (x-b+at18 z (mass b)) := by
  intro i
  by_cases e : z=i
  · subst i
    have a := hx z
    have m : mass b≤mass q := sum_le_sum fun j _ => (hq j).2
    have n : 0≤mass b := sum_nonneg fun j _ => (hq j).1
    simp [cap18,at18,qz] at a ⊢
    constructor <;> linarith [a.1,a.2,(hq z).1,(hq z).2]
  simpa [at18,e] using used i (Ne.symm e)

end AuditXVIII
