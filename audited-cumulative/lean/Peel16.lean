import Joint13
noncomputable section
namespace AuditXVI
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

def restrict16 (x : V → ℝ) (S : Finset V) (i : V) := if i ∈ S then x i else 0

theorem denseCore (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (x : V → ℝ) (hx : ∀ i,0≤x i) (mx : 0<mass x) (qx : 0<Q A x) :
    ∃ b : V → ℝ,(∀ i,0≤b i ∧ b i≤x i) ∧ 0<mass b ∧ Q A x/mass x≤Q A b/mass b ∧
      ∀ i,0<b i → Q A b/mass b≤T A b i := by
  obtain ⟨S,_,opt⟩ := exists_max_image (univ : Finset (Finset V))
    (fun S => Q A (restrict16 x S)/mass (restrict16 x S)) univ_nonempty
  let b := restrict16 x S
  have box (i : V) : 0≤b i ∧ b i≤x i := by
    unfold b restrict16
    split <;> simp [hx]
  have r : Q A x/mass x≤Q A b/mass b := by
    have e : restrict16 x univ=x := by funext i;simp [restrict16]
    simpa only [e] using opt univ (mem_univ _)
  have m : 0<mass b := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => (box i).1) ?_
    intro h
    change 0=mass b at h
    rw [←h,div_zero] at r
    exact (not_le.mpr (div_pos qx mx)) r
  refine ⟨b,box,m,r,?_⟩
  intro i hi
  let y : V → ℝ := fun j => if i=j then b i else 0
  have del : restrict16 x (S.erase i)=b-y := by
    funext j
    by_cases h : i=j
    · subst j;simp [restrict16,y]
    simp [restrict16,b,y,h,Ne.symm h]
  have md : mass (b-y)=mass b-b i := by simp [mass,y,sum_sub_distrib]
  have qd : Q A (b-y)=Q A b-b i*T A b i := by
    rw [diffQ s,symmetry s b]
    have a (z : V → ℝ) : B A y z=b i*T A z i := by simp [B,y]
    have c : T A y i=0 := by simp [T,y,diag]
    unfold Q
    rw [a,a,c];ring
  have z : 0≤mass (b-y) := by
    apply sum_nonneg
    intro j _
    by_cases h : i=j
    · subst j;simp [y]
    simpa [y,h] using (box j).1
  have ub : Q A (b-y)≤Q A b/mass b*mass (b-y) := by
    rcases z.eq_or_lt with e|e
    · have yz : b-y=0 := by
        funext j
        have u (k : V) : 0≤(b-y) k := by
          by_cases h : i=k
          · subst k;simp [y]
          simpa [y,h] using (box k).1
        exact le_antisymm ((single_le_sum (f:=b-y) (fun k _ => u k) (mem_univ j)).trans e.ge) (u j)
      rw [←e,yz];simp [Q,B]
    apply (div_le_iff₀ e).mp
    simpa only [del] using opt (S.erase i) (mem_univ _)
  rw [md,qd] at ub
  apply le_of_mul_le_mul_left _ hi
  linarith [div_mul_cancel₀ (Q A b) m.ne']

def hood16 (A : V → V → ℝ) (b : V → ℝ) (i j : V) := A i j*b j

theorem moment16 (s : ∀ i j,A i j=A j i) (b : V → ℝ) :
    ∑ i,b i*B A (hood16 A b i) b=∑ i,b i*(T A b i)^2 := by
  unfold B hood16
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [pow_two]
  conv_rhs => arg 2;arg 1;unfold T
  rw [sum_mul,mul_sum]
  exact sum_congr rfl fun j _ => by rw [s j i];ring

theorem goodPivot (s : ∀ i j,A i j=A j i) (b : V → ℝ) (hb : ∀ i,0≤b i)
    (m : 0<mass b) (a : ℝ) (ap : 0<a) (qa : Q A b=a*mass b)
    (floorD : ∀ i,0<b i → a≤T A b i) :
    ∃ i,0<b i ∧ 4*a^3≤T A b i*(B A (hood16 A b i) b-a*T A b i) := by
  by_contra! bad
  let f := fun i => b i*(B A (hood16 A b i) b+4*a*T A b i)
  let g := fun i => b i*((T A b i)^2+8*a^2)
  have lt (i : V) (hi : 0<b i) : f i<g i := by
    apply mul_lt_mul_of_pos_left _ hi
    apply lt_of_mul_lt_mul_left _ (ap.trans_le (floorD i hi)).le
    linarith only [bad i hi,mul_nonneg (sub_nonneg.mpr (floorD i hi)) (sq_nonneg (T A b i-2*a))]
  obtain ⟨i,hi⟩ : ∃ i,0<b i := by
    by_contra! h
    exact m.not_ge (sum_nonpos fun j _ => h j)
  have h : ∑ i,f i<∑ i,g i := by
    apply sum_lt_sum _ ⟨i,mem_univ i,lt i hi⟩
    intro j _
    rcases (hb j).eq_or_lt with e|e
    · simp [f,g,←e]
    exact (lt j e).le
  have eq : ∑ i,b i*T A b i=2*a*mass b := by unfold Q B at qa;linarith
  simp only [f,g,mul_add,sum_add_distrib,show ∀ j,b j*(4*a*T A b j)=4*a*(b j*T A b j) from
    fun j => by ring,←mul_sum,←sum_mul,moment16 s,eq] at h
  unfold mass at *
  linarith

end AuditXVI
