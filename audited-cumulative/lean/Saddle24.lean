import Mathlib.Algebra.BigOperators.Field
import InsertionMini
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace AuditXXIV
open Finset Classical
set_option maxHeartbeats 1800000
variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
def law (p : S → ℝ) := (∀ s,0≤p s) ∧ ∑ s,p s=1

theorem uniform [Nonempty S] (a : S → ℝ) (h : ∀ i,0<a i) :
    ∃ g : ℝ,0<g ∧ ∀ i,g≤a i := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ a univ_nonempty
  exact ⟨_,h i,fun j => hi j (mem_univ _)⟩

theorem perturb [Nonempty S] (q a : S → ℝ) (t : ℝ) (n : 0≤t)
    (sep : ∀ i,0<t*q i+a i) : ∃ b : ℝ,0<b ∧ ∀ i,0<b*q i+a i := by
  obtain ⟨g,p,h⟩ := uniform _ sep
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  let r := g/(2*(1+|q i|))
  have rp : 0<r := by unfold r;positivity
  have eq : r*(2*(1+|q i|))=g := div_mul_cancel₀ _ (by positivity)
  refine ⟨t+r,by linarith,fun j => ?_⟩
  have l : -q j≤|q i| := (neg_le_abs _).trans (hi j (mem_univ _))
  linarith [mul_le_mul_of_nonneg_left l rp.le,h j]

theorem average (p : S → ℝ) (h : law p) (a b : S → ℝ) (g : ℝ)
    (sep : ∀ s,g≤a s-b s) (ok : ∑ s,p s*a s≤0) :
    ∑ s,p s*b s≤ -g := by
  have t := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (sep s) (h.1 s)
  simp only [←sum_mul,h.2,one_mul,mul_sub,sum_sub_distrib] at t
  linarith

theorem combined [Nonempty S] (q : S → ℝ) (L : S → I → ℝ) (R : S → J → ℝ)
    (eligible : ∀ u : I → ℝ, ∃ p : S → ℝ, law p ∧
      ∑ s,p s*(q s+∑ i,u i*L s i)≤0) :
    (∃ p : S → ℝ,law p ∧ ∑ s,p s*q s≤0 ∧
      (∀ i,∑ s,p s*L s i≤0) ∧ ∀ j,0≤∑ s,p s*R s j) ∨
    ∃ (u : I → ℝ) (f : J → ℝ) (g : ℝ),law f ∧ 0<g ∧
      ∀ p : S → ℝ,law p → ∑ s,p s*(q s+∑ i,u i*L s i)≤0 →
        ∑ s,p s*(∑ j,f j*R s j)≤ -g := by
  let A (s : S) : Option (I ⊕ J) → ℝ
    | none => q s
    | some (.inl i) => L s i
    | some (.inr j) => -R s j
  by_cases h : ∀ z : Option (I ⊕ J) → ℝ,(∀ i,0≤z i) → ∃ s,∑ i,z i*A s i≤0
  · obtain ⟨p,n,m,c⟩ := Insertion.minimax A h
    refine .inl ⟨p,⟨n,m⟩,c none,fun i => c (some (.inl i)),fun j => ?_⟩
    simpa [A] using c (some (.inr j))
  push Not at h
  obtain ⟨z,n,e⟩ := h
  let l (i : I) := z (some (.inl i))
  let r (j : J) := z (some (.inr j))
  have ee (s : S) : 0<z none*q s+((∑ i,l i*L s i)-(∑ j,r j*R s j)) := by
    simpa [Fintype.sum_option,Fintype.sum_sum_type,A,l,r,sub_eq_add_neg,add_comm] using e s
  obtain ⟨t,pt,st⟩ := perturb q _ _ (n none) ee
  let u (i : I) := l i/t
  let a (s : S) := q s+∑ i,u i*L s i
  let b (s : S) := ∑ j,r j*R s j
  have eq (s : S) : t*a s=t*q s+∑ i,l i*L s i := by
    unfold a u
    rw [mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by field_simp
  obtain ⟨g,pg,sg⟩ := uniform (fun s => t*a s-b s) (fun s => by rw [eq];unfold b;linarith [st s])
  have test (p : S → ℝ) (hp : law p) (ok : ∑ s,p s*a s≤0) : ∑ s,p s*b s≤ -g := by
    apply average p hp (fun s => t*a s) b g sg
    simpa only [mul_sum,mul_left_comm (p _) t] using mul_nonpos_of_nonneg_of_nonpos pt.le ok
  have rn : ∀ j,0≤r j := fun j => n _
  have pos : 0<∑ j,r j := by
    by_contra! bad
    have zero : ∀ j,r j=0 := fun j => le_antisymm
      ((single_le_sum (f:=r) (fun i _ => rn i) (mem_univ j)).trans bad) (rn j)
    obtain ⟨p,hp,ok⟩ := eligible u
    have k := test p hp ok
    simp [b,zero] at k
    linarith
  refine .inr ⟨u,fun j => r j/(∑ i,r i),g/(∑ i,r i),
    ⟨fun j => div_nonneg (rn j) pos.le,by rw [←sum_div,div_self pos.ne']⟩,
    div_pos pg pos,fun p hp ok => ?_⟩
  simp only [div_mul_eq_mul_div,←sum_div,←mul_div_assoc,←neg_div]
  exact div_le_div_of_nonneg_right (test p hp ok) pos.le

theorem mixed (m p q b h j σ Z x y f g penalty : ℝ) (zero : f*g=0) :
    -m*(p+q)+σ*b*(h+j)+Z*(x+f)*(y+g)-penalty =
    (-m*p+σ*b*h+Z*x*y-penalty)+(-m*q+σ*b*j+Z*(x*g+f*y)) := by
  linarith [congrArg (fun t => Z*t) zero]

theorem incidence (z W F k : S → ℝ) (t : ℝ)
    (norm : ∑ i,W i*F i=1) (sign : 0≤∑ i,(z i-17/50*W i+t*k i)*F i) :
    0≤(∑ i,z i*F i)-17/50+t*∑ i,k i*F i := by
  simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum,norm,mul_one] at sign
  exact sign

theorem maximizeTags (π : S → ℝ) (a : S → I → ℝ) (cost : S → I → ℝ)
    (m : S → ℝ) (n : ∀ s i,0≤a s i) (law' : ∀ s,∑ i,a s i=π s)
    (top : ∀ s i,cost s i≤m s) :
    ∑ s,∑ i,a s i*cost s i≤∑ s,π s*m s := by
  apply sum_le_sum
  intro s _
  rw [←law' s,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (top s i) (n s i)

theorem tagAttain (π : S → ℝ) (cost : S → I → ℝ) (m : S → ℝ)
    (n : ∀ s,0≤π s) (best : ∀ s,∃ i,cost s i=m s) :
    ∃ a : S → I → ℝ,(∀ s i,0≤a s i) ∧ (∀ s,∑ i,a s i=π s) ∧
      ∑ s,∑ i,a s i*cost s i=∑ s,π s*m s := by
  choose k hk using best
  refine ⟨fun s i => if i=k s then π s else 0,?_,?_,?_⟩
  · intro s i;by_cases h : i=k s <;> simp [h,n]
  · simp
  simp [ite_mul,hk]

theorem penalty (η F d : ℝ) (e : 0<η) (p : 0≤F) (u : d≤F) :
    0<η/(2*(1+F)) ∧ η/(2*(1+F))*d≤η/2 := by
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0<2*(1+F))).mpr
    (by linarith [mul_le_mul_of_nonneg_left u e.le])

theorem gapTransfer (x y a b e : ℝ) (x' : x-a≤e) (y' : b-y≤e)
    (won : a≤b) (gap : x≤y ∨ 2*e<x-y) : x≤y := by rcases gap with h|h <;> linarith

theorem radius (η κ ε c score D : ℝ) (e : 0<η) (n : 0≤κ)
    (s : score≤ -η+η/4) (h : D≤1+1/2) (test : 0≤score+κ*D)
    (cap : κ*(1+ε-c)=0) : η/2≤κ ∧ c=1+ε := by
  have lo : η/2≤κ := by linarith [mul_le_mul_of_nonneg_left h n]
  exact ⟨lo,by linarith [(mul_eq_zero.mp cap).resolve_left (by linarith)]⟩

theorem forced (b η κ ε : ℝ) (n : 0≤b) (p : 0≤ε) (h : η/4≤κ) :
    b*η*ε≤4*b*κ*ε := by linarith [mul_le_mul_of_nonneg_left h (mul_nonneg n p)]

theorem cell (P L J d : ℝ) (linear : L≤J*d^2/8)
    (err : P-L≤J*d^2/8) : P≤J*d^2/4 := by linarith

end AuditXXIV
