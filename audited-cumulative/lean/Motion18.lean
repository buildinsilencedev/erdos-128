import Return18
noncomputable section
namespace AuditXVIII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem osc18 (x y f : V → ℝ) (a b : ℝ) (eq : mass x=mass y)
    (range : ∀ i,a≤f i ∧ f i≤b) :
    ∑ i,(x i-y i)*f i≤tv18 x y*(b-a) := by
  have e (i : V) : (x i-y i)*f i≤|x i-y i| *((b-a)/2)+(x i-y i)*((a+b)/2) := by
    rcases le_total (x i) (y i) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonpos_left (range i).1 (sub_nonpos.mpr h)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left (range i).2 (sub_nonneg.mpr h)]
  have u := sum_le_sum (s:=univ) fun i _ => e i
  rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib] at u
  unfold mass at eq
  rw [eq] at u
  unfold tv18
  linarith

theorem R9 (s : ∀ i j,A i j=A j i) (x K q b : V → ℝ) (z : V) (l p h : ℝ)
    (diag : A z z=0) (hx : box18 W x) (mx : mass x=h) (_mk : mass K=h) (hq : box18 q b)
    (qz : q z=0) (fit : mass q≤W z) (miss : T A b z=0)
    (support : supports18 A (cap18 W q z) l p h)
    (price : T A K z=l) (tight : Q A K-p=l*mass b-B A b K-Q A b) :
    Q A K-Q A x≤B A (x-K) (b-at18 z (tau18 W q z x)) := by
  have d := R8 s x q b z l p h diag hx mx hq qz fit miss support
  rw [bsub16,symmetry s (x-K) _,symmetry s (x-K) _,bsub16,bsub16,pointB,pointB,price]
  linarith

theorem R10 (s : ∀ i j,A i j=A j i) (x K q b : V → ℝ) (z : V) (l p h : ℝ)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1)
    (diag : A z z=0) (hx : box18 W x) (mx : mass x=h) (mk : mass K=h) (hq : box18 q b)
    (qz : q z=0) (fit : mass q≤W z) (miss : T A b z=0)
    (support : supports18 A (cap18 W q z) l p h)
    (price : T A K z=l) (tight : Q A K-p=l*mass b-B A b K-Q A b) (goal : Q A x≤p) :
    Q A K-p≤tv18 x K*(mass b+tau18 W q z x) ∧ Q A K-p≤tv18 x K*(2*mass q) := by
  let t := tau18 W q z x
  obtain ⟨tn,tm⟩ := (safe18 x q b z hx hq qz fit).2
  have rng (i : V) : -t≤T A (b-at18 z t) i ∧ T A (b-at18 z t) i≤mass b := by
    have e : T A (b-at18 z t) i=T A b i-A i z*t := by
      simp [T,mul_sub,sum_sub_distrib,at18]
    have n : 0≤T A b i := sum_nonneg fun j _ => mul_nonneg (a0 i j) (hq j).1
    have u : T A b i≤mass b := sum_le_sum fun j _ => mul_le_of_le_one_left (hq j).1 (a1 i j)
    have tp : 0≤t := tn
    rw [e]
    constructor <;> linarith [mul_nonneg (a0 i z) tp,mul_le_of_le_one_left tp (a1 i z)]
  have e := osc18 x K _ _ _ (mx.trans mk.symm) rng
  rw [sub_neg_eq_add] at e
  have g := R9 s x K q b z l p h diag hx mx mk hq qz fit miss support price tight
  have d : Q A K-p≤tv18 x K*(mass b+t) := (sub_le_sub_left goal _).trans (g.trans e)
  have m : mass b≤mass q := sum_le_sum fun j _ => (hq j).2
  have vn : 0≤tv18 x K := div_nonneg (sum_nonneg fun i _ => abs_nonneg _) (by norm_num)
  exact ⟨d,d.trans (mul_le_mul_of_nonneg_left (by unfold t;linarith) vn)⟩

variable {I : Type} [Fintype I]
theorem meanE5 (p : I → ℝ) (q : V → ℝ) (P : I → V → ℝ) (L e : I → ℝ) (c : ℝ)
    (row : ∀ j,q j=0 ∨ ∑ i,p i*P i j=c)
    (payment : ∀ i,L i=(∑ j,q j*P i j)+e i) :
    ∑ i,p i*L i=c*mass q+∑ i,p i*e i := by
  simp only [payment,mul_add,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rcases row j with h|h
  · simp [h]
  rw [←h,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem R11 (p L e D : I → ℝ) (m c : ℝ) (mp : 0<m)
    (np : ∀ i,0≤p i) (mean : ∑ i,p i*L i=c*m+∑ i,p i*e i)
    (dist : ∀ i,L i≤D i*(2*m)) :
    c/2+(∑ i,p i*e i)/(2*m)≤∑ i,p i*D i := by
  have g := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (dist i) (np i)
  simp only [←mul_assoc,←sum_mul] at g
  rw [mean] at g
  field_simp
  linarith

theorem farMember (p L e : I → ℝ) (m c : ℝ) (mp : 0<m)
    (np : ∀ i,0≤p i) (one : ∑ i,p i=1) (pos : ∀ i,0≤e i)
    (mean : ∑ i,p i*L i=c*m+∑ i,p i*e i) :
    ∃ i,0<p i ∧ ∀ d : ℝ,L i≤d*(2*m) → c/2≤d := by
  obtain ⟨j,hj⟩ : ∃ j,0<p j := by
    by_contra! h
    linarith [sum_nonpos (s:=univ) fun i _ => h i]
  by_contra! fail
  have lt (i : I) (hi : 0<p i) : L i<c*m := by
    obtain ⟨d,h,k⟩ := fail i hi
    linarith [mul_lt_mul_of_pos_right k mp]
  have le (i : I) (_ : i∈univ) : p i*L i≤p i*(c*m) := by
    rcases (np i).eq_or_lt with h|h
    · rw [←h];simp
    exact mul_le_mul_of_nonneg_left (lt i h).le h.le
  have s := sum_lt_sum le ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt j hj) hj⟩
  rw [mean,←sum_mul,one] at s
  linarith [sum_nonneg (s:=univ) fun i _ => mul_nonneg (np i) (pos i)]

end AuditXVIII
