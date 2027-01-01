import Peel16
noncomputable section
namespace AuditXVI
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem hoodFacts (s : ∀ i j,A i j=A j i) (a0 : ∀ i j,0≤A i j)
    (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (b : V → ℝ) (hb : ∀ i,0≤b i) (i : V) :
    Q A (hood16 A b i)=0 ∧ Q A b≤mass b*(mass b-T A b i) := by
  let y := hood16 A b i
  have qy : Q A y=0 := by
    unfold Q B T
    simp only [mul_sum]
    suffices h : ∀ j k,y j*(A j k*y k)=0 by simp [h]
    intro j k
    unfold y hood16
    rw [show A i j * b j * (A j k * (A i k * b k))=A i j*A j k*A i k*(b j*b k) by ring,tri,zero_mul]
  have lo (j : V) : 0≤b j-y j := sub_nonneg.mpr (mul_le_of_le_one_left (hb j) (a1 i j))
  have e := qn a0 (x:=b-y) lo
  rw [diffQ s,qy] at e
  have h : B A (b-y) b≤(mass b-T A b i)*mass b := by
    rw [show mass b-T A b i=mass (b-y) by simp [mass,T,y,hood16,sum_sub_distrib]]
    unfold B mass
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => mul_le_of_le_one_left (hb k) (a1 j k)) (lo j)
  rw [symmetry s,show b-y=step b y (-1) by funext j;simp [step,sub_eq_add_neg],stepB] at h
  refine ⟨qy,?_⟩
  unfold Q at *
  linarith

theorem reserveDirection (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (x : V → ℝ) (hx : ∀ i,0≤x i) (mx : 0<mass x) :
    ∃ r : V → ℝ,mass r=0 ∧ (∀ j,|r j|≤(1-Q A x/(mass x)^2)*x j) ∧
      4*(Q A x)^3/(mass x)^4≤ -Q A r := by
  rcases (qn a0 hx).eq_or_lt with z|z
  · refine ⟨0,by simp [mass],fun j => ?_,?_⟩
    · simpa [←z] using hx j
    rw [←z];simp [Q,B]
  obtain ⟨b,hb,m,comp,fl⟩ := denseCore s diag x hx mx z
  let a := Q A b/mass b
  have ap : 0<a := (div_pos z mx).trans_le comp
  have qa : Q A b=a*mass b := (div_mul_cancel₀ _ m.ne').symm
  have bm : mass b≤mass x := sum_le_sum fun i _ => (hb i).2
  obtain ⟨i,hi,p⟩ := goodPivot s b (fun j => (hb j).1) m a ap qa fl
  obtain ⟨q0,qb⟩ := hoodFacts s a0 a1 tri b (fun j => (hb j).1) i
  let d := T A b i
  have lower : a≤d := fl i hi
  have upper : d≤mass b-a := by
    apply le_of_mul_le_mul_left _ m
    unfold d
    linarith
  have cx : Q A x/(mass x)^2≤a/mass b := by
    rw [show Q A x/(mass x)^2=Q A x/mass x/mass x by field_simp]
    exact div_le_div₀ ap.le comp m bm
  refine ⟨step (hood16 A b i) b (-d/mass b),?_,?_,?_⟩
  · rw [stepMass,div_mul_cancel₀ _ m.ne']
    change d + -d=0
    ring
  · intro j
    have h : |A i j + -d/mass b|≤1-a/mass b := by
      rw [abs_le]
      constructor
      · have e : d/mass b≤1-a/mass b := by field_simp;linarith
        rw [neg_div];linarith [a0 i j]
      rw [neg_div]
      linarith [a1 i j,div_le_div_of_nonneg_right lower m.le]
    rw [show step (hood16 A b i) b (-d/mass b) j=(A i j + -d/mass b)*b j by
      unfold step hood16;ring,abs_mul,abs_of_nonneg (hb j).1]
    exact mul_le_mul (h.trans (sub_le_sub_left cx _)) (hb j).2 (hb j).1
      ((abs_nonneg _).trans (h.trans (sub_le_sub_left cx _)))
  · rw [stepQ s,q0,symmetry s b,qa]
    calc
      _ = 4*(Q A x/mass x)^3/mass x := by field_simp
      _ ≤ 4*a^3/mass b := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos z mx).le comp 3) (by norm_num))
        m bm
      _ ≤ _ := by
        field_simp
        unfold d
        linarith

theorem scaledReserve (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (x : V → ℝ) (hx : ∀ i,0≤x i) (mx : 0<mass x)
    (c : ℝ) (cp : 0<c) (hc : 1-Q A x/(mass x)^2≤c) :
    ∃ r : V → ℝ,mass r=0 ∧ (∀ j,|r j|≤x j) ∧ 4*(Q A x)^3/(mass x)^4/c^2≤ -Q A r := by
  obtain ⟨r,hr,box,pr⟩ := reserveDirection s diag a0 a1 tri x hx mx
  refine ⟨step 0 r (1/c),by rw [stepMass,hr];simp [mass],?_,?_⟩
  · intro j
    simp only [step,Pi.zero_apply,zero_add,abs_mul,abs_of_pos (one_div_pos.mpr cp)]
    rw [one_div,inv_mul_le_iff₀ cp]
    exact (box j).trans (mul_le_mul_of_nonneg_right hc (hx j))
  rw [stepQ s,show Q A 0=0 by simp [Q,B],show B A r 0=0 by simp [B,T]]
  convert div_le_div_of_nonneg_right pr (sq_nonneg c) using 1
  ring

theorem scalePositive (a1 : ∀ i j,A i j≤1) (x : V → ℝ) (hx : ∀ i,0≤x i)
    (m : 0<mass x) : 0<1-Q A x/(mass x)^2 := by
  have h : B A x x≤mass x*mass x := by
    unfold B mass
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_of_le_one_left (hx j) (a1 i j)) (hx i)
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity)]
  unfold Q
  nlinarith

theorem reserveExcess (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (x y : V → ℝ) (hx : ∀ i,0≤x i) (mx : 0<mass x) (hy : ok W y)
    (box : ∀ j,x j≤min (y j) (W j-y j)) (β : ℝ) (best : ∀ z,ok W z → β≤Q A z)
    (c : ℝ) (hc : 1-Q A x/(mass x)^2≤c) :
    4*(Q A x)^3/(mass x)^4/c^2≤Q A y-β := by
  obtain ⟨r,m,b,h⟩ := scaledReserve s diag a0 a1 tri x hx mx c
    ((scalePositive a1 x hx mx).trans_le hc) hc
  have u := move86 s y r β 1 best hy m (by norm_num)
    (fun j => by rw [one_mul];exact (b j).trans (box j))
  linarith [abs_nonneg (B A r y)]

theorem twoSelectors (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (x y z : V → ℝ) (hx : ∀ i,0≤x i) (mx : 0<mass x) (hy : ok W y) (hz : ok W z)
    (box : ∀ j,x j≤|y j-z j|) (β : ℝ) (best : ∀ t,ok W t → β≤Q A t) :
    4*(Q A x)^3/(mass x)^4≤ -Q A (y-z)+2*((Q A y-β)+(Q A z-β)) := by
  let b := step 0 x (1/2)
  let u := step 0 (y+z) (1/2)
  have half (v : V → ℝ) : mass (step 0 v (1/2))=mass v/2 := by
    rw [stepMass,show mass (0 : V → ℝ)=0 by simp [mass]];ring
  have cost (v : V → ℝ) : Q A (step 0 v (1/2))=Q A v/4 := by
    rw [stepQ s,show Q A 0=0 by simp [Q,B],show B A v 0=0 by simp [B,T]];ring
  have bu (i : V) : 0≤b i ∧ b i≤min (u i) (W i-u i) := by
    have o := box i
    unfold u b step
    simp only [Pi.zero_apply,Pi.add_apply,le_min_iff]
    rcases le_total (z i) (y i) with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at o
      constructor
      · linarith [hx i]
      constructor <;> linarith [(hy.1 i).2,(hz.1 i).1]
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at o
    constructor
    · linarith [hx i]
    constructor <;> linarith [(hy.1 i).1,(hz.1 i).2]
  have hu : ok W u := by
    constructor
    · intro i
      have g := (bu i).1.trans (bu i).2
      exact ⟨g.trans (min_le_left _ _),sub_nonneg.mp (g.trans (min_le_right _ _))⟩
    unfold u
    rw [half,show mass (y+z)=mass y+mass z by simp [mass,sum_add_distrib],hy.2,hz.2];norm_num
  have mb : 0<mass b := by rw [show mass b=mass x/2 from half x];positivity
  have nn := qn a0 (x:=b) (fun i => (bu i).1)
  have g := reserveExcess s diag a0 a1 tri b u (fun i => (bu i).1) mb hu
    (fun i => (bu i).2) β best 1 (sub_le_self _ (by positivity))
  unfold b u at g
  rw [cost,cost,half,qadd s,one_pow,div_one] at g
  rw [diffQ s]
  field_simp at g ⊢
  linarith

end AuditXVI
