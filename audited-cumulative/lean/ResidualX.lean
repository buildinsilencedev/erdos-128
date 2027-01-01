import SupplyX
import PriceX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1200000
def diag (A : V → V → ℝ) (W x J : V → ℝ) (l : ℝ) (i : V) :=
  J i*(l-T A x i)/W i
def excess (a : ℝ) := max 0 (-a-δ/4)
def slope (W J h : V → ℝ) := ∑ i,J i*h i^2/W i
def value (A : V → V → ℝ) (W x J : V → ℝ) (l : ℝ) (h : V → ℝ) :=
  H A (diag A W x J l) h+δ/4*norm W h
def box (W h : V → ℝ) := (∑ i,h i)=0 ∧ ∀ i,|h i|≤W i

theorem cellX (W x J t l y D u : ℝ) (wp : 0<W) (sat : x=W*(1+J))
    (pm : J=1 ∨ J= -1) (yp : 0<y) (cap : y≤5001*W)
    (dd : D=max 0 (J*(l-t))/W) (eq : (D+δ/W)*y=u) :
    D*(y-x)^2+δ*(y^2/W-2*y)+u*(2*W-y) ≤
      2*((y-x)*t)-2*l*(y-x)+δ/2*(y+x)+10002*(W*excess (J*(l-t))) := by
  let a := J*(l-t)
  let R := max 0 a-a
  have e : 0≤R := sub_nonneg.mpr (le_max_right _ _)
  have f : R≤δ/4+excess a := by
    unfold R excess
    rcases le_total 0 a with h|h
    · rw [max_eq_right h]; linarith [le_max_left (0:ℝ) (-a-δ/4),show 0<δ by norm_num [δ]]
    rw [max_eq_left h]; linarith [le_max_right (0:ℝ) (-a-δ/4)]
  have g : 0≤excess a := le_max_left _ _
  have h : D*W=a+R := by rw [dd,div_mul_cancel₀ _ wp.ne'];unfold R a;ring
  have q : δ*(y^2/W-2*y)+u*(2*W-y)=D*y*(2*W-y) := by rw [←eq];field_simp;ring
  rw [add_assoc,q]
  change _ ≤ _+10002*(W*excess a)
  have eqn : D*(y-x)^2+D*y*(2*W-y)=2*((y-x)*t)-2*l*(y-x)-2*J*R*(y-x) := by
    rw [sat,show R=D*W-a by linarith]
    unfold a
    rcases pm with h|h <;> rw [h] <;> ring
  rw [eqn]
  have xp : 0≤x := by rcases pm with h|h <;> rw [sat,h] <;> linarith
  have xu : x≤5001*W := by rcases pm with h|h <;> rw [sat,h] <;> linarith
  have d : 0≤δ := by norm_num [δ]
  rcases pm with j|j <;> rw [j]
  · linarith [mul_le_mul_of_nonneg_right f xp,mul_le_mul_of_nonneg_left xu g,mul_nonneg e yp.le,mul_nonneg d yp.le]
  linarith [mul_le_mul_of_nonneg_right f yp.le,mul_le_mul_of_nonneg_left cap g,mul_nonneg e xp,mul_nonneg d xp]

theorem smallX {A : V → V → ℝ} {W x J : V → ℝ} {l : ℝ}
    (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : ∀ i,0<W i) (m : ∑ i,W i=1) (v : legal W x)
    (sat : ∀ i,x i=W i*(1+J i)) (sign : ∀ i,J i=1 ∨ J i= -1)
    (cost : 4/25 ≤ B A x x) (lb : 0≤l) (ub : l≤1)
    (small : (∑ i,W i*excess (J i*(l-T A x i))) ≤ 1/10^9) :
    trial A W (diag A W x J l) := by
  let D := fun i => max 0 (J i*(l-T A x i))/W i
  have bd (i) : 0≤D i ∧ D i*W i≤1 := by
    have e := unitD bi (fun j => (v.2 j).1) v.1 i
    unfold D
    rw [div_mul_cancel₀ _ (p i).ne']
    exact ⟨div_nonneg (le_max_left _ _) (p i).le,max_le (by norm_num)
      (by rcases sign i with h|h <;> rw [h] <;> linarith)⟩
  obtain ⟨u,y,du,uu,pn,ym,eq,cap⟩ := inverse W D p m bd
  have t : trial A W D := by
    rcases le_or_gt (B A y y-u) b with e|e
    · refine low12 p v ym pn cap uu cost ?_ e
      have f (i) := cellX _ _ _ (T A x i) l _ _ u (p i) (sat i) (sign i) (pn i)
        (by have g := (cap i).trans (mul_le_mul_of_nonneg_right uu (p i).le);unfold δ at g;linarith)
        rfl (eq i)
      have a := sum_le_sum (s:=univ) fun i _ => f i
      simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,ym,v.1,m] at a
      have h := plus s (y-x) x
      rw [sub_add_cancel] at h
      unfold H norm
      unfold B at *
      simp only [Pi.sub_apply] at h ⊢
      unfold δ at *
      linarith only [h,a,small]
    have z := haveSupply s bi tf ym pn (by unfold δ at du; unfold b at e;unfold c;linarith)
    exact high12 p pn cap du eq z.1 e z.2
  obtain ⟨h,z,a,g⟩ := t
  refine ⟨h,z,a,le_trans (add_le_add_left ?_ _) g⟩
  unfold H
  apply add_le_add_right
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right _ _) (p i).le) (sq_nonneg _)

end AuditXII
