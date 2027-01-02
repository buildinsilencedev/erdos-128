import ConeLaw
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXII
open Finset Classical
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V]

open ExactLaw
variable {D : Type} [Nonempty V]

theorem alternative (A : D → V → ℝ)
    (mix : ∀ (u : Finset D) (p : u → ℝ), Law p → ∃ d,∀ i,A d i=∑ j,p j*A j.val i)
    (bad : ∀ d,∃ i,A d i≤0) : ∃ p,Law p ∧ ∀ d,mean p (A d)≤0 := by
  apply separate A
  intro u z n
  let m := ∑ j,z j
  have h : 0≤m := sum_nonneg fun i _ => n i
  rcases h.eq_or_lt with e|e
  · have zero (i : u) : z i=0 := le_antisymm
      ((single_le_sum (f:=z) (fun j _ => n j) (mem_univ i)).trans e.ge) (n i)
    exact ⟨Classical.arbitrary V,by simp [zero]⟩
  obtain ⟨d,g⟩ := mix u (fun i => z i/m)
    ⟨fun i => div_nonneg (n i) e.le, by rw [←sum_div];exact div_self e.ne'⟩
  obtain ⟨i,t⟩ := bad d
  rw [g] at t
  simp only [div_mul_eq_mul_div,←sum_div] at t
  exact ⟨i,by simpa using (div_le_iff₀ e).mp t⟩


theorem affineDual (L : D → V → ℝ) (h : V → ℝ)
    (comb : ∀ (u : Finset D) (p : u → ℝ), ∃ d,∀ i,L d i=∑ j,p j*L j.val i)
    (scale : ∀ d t,∃ e,∀ i,L e i=t*L d i)
    (bad : ∀ d,∃ i,L d i+h i≤0) :
    ∃ p,Law p ∧ mean p h≤0 ∧ ∀ d,mean p (L d)=0 := by
  have mix (u : Finset D) (p : u → ℝ) (law : Law p) :
      ∃ d,∀ i,L d i+h i=∑ j,p j*(L j.val i+h i) := by
    obtain ⟨d,g⟩ := comb u p
    exact ⟨d,fun i => by simp only [g,mul_add,sum_add_distrib,←sum_mul,law.2,one_mul]⟩
  obtain ⟨p,hp,b⟩ := alternative (fun d i => L d i+h i) mix bad
  have le (d : D) (t : ℝ) : t*mean p (L d)+mean p h≤0 := by
    obtain ⟨e,g⟩ := scale d t
    have v := b e
    unfold mean at *
    simp only [g,mul_add,sum_add_distrib] at v
    rw [mul_sum]
    refine le_trans (le_of_eq (congrArg (fun x => x+∑ i,p i*h i) ?_)) v
    exact sum_congr rfl fun i _ => by ring
  obtain ⟨d,_⟩ := comb ∅ (fun _ => 0)
  refine ⟨p,hp,by simpa using le d 0,fun d => ?_⟩
  by_contra n
  have q := le d ((1-mean p h)/mean p (L d))
  rw [div_mul_cancel₀ _ n] at q
  linarith

variable {I E : Type} [Fintype I] [Fintype E]
theorem normalize (t : D → I → ℝ) (r : D → E → ℝ)
    (h : I → ℝ) (g : E → ℝ)
    (p : I → ℝ) (q : E → ℝ) (pn : ∀ i,0≤p i) (qn : ∀ e,0≤q e)
    (tot : (∑ i,p i)+(∑ e,q e)=1)
    (release : ∃ d,∀ e,0<r d e)
    (cancel : ∀ d,mean p (t d)+mean q (r d)=0)
    (pay : mean p h+mean q g≤0) :
    ∃ μ Z,Law μ ∧ (∀ e,0≤Z e) ∧ (∀ d,mean μ (t d)+mean Z (r d)=0) ∧
      mean μ h+mean Z g≤0 := by
  let m := ∑ i,p i
  have pos : 0<m := by
    by_contra! n
    have z (i : I) : p i=0 := le_antisymm
      ((single_le_sum (f:=p) (fun j _ => pn j) (mem_univ i)).trans n) (pn i)
    obtain ⟨d,u⟩ := release
    have c := cancel d
    obtain ⟨e,a⟩ : ∃ e,0<q e := by
      by_contra! b
      change m+_=1 at tot
      linarith [sum_nonpos (s:=univ) fun i _ => b i]
    have v := single_le_sum (f:=fun i => q i*r d i)
      (fun i _ => mul_nonneg (qn i) (u i).le) (mem_univ e)
    simp only [mean,z,zero_mul,sum_const_zero] at c
    linarith [mul_pos a (u e)]
  refine ⟨fun i => p i/m,fun e => q e/m,
    ⟨fun i => div_nonneg (pn i) pos.le,by rw [←sum_div];exact div_self pos.ne'⟩,
    fun e => div_nonneg (qn e) pos.le,fun d => ?_,?_⟩
  · simp only [mean,div_mul_eq_mul_div,←sum_div,←add_div]
    exact (div_eq_zero_iff.mpr (Or.inl (cancel d)))
  simp only [mean,div_mul_eq_mul_div,←sum_div,←add_div]
  exact div_nonpos_of_nonpos_of_nonneg pay pos.le

theorem B9 [Nonempty I] (t : D → I → ℝ) (r : D → E → ℝ)
    (u : I → ℝ) (v : E → ℝ) (a w : ℝ)
    (comb : ∀ (s : Finset D) (p : s → ℝ), ∃ d,
      (∀ i,t d i=∑ j,p j*t j.val i) ∧ (∀ e,r d e=∑ j,p j*r j.val e))
    (scale : ∀ d c,∃ f,(∀ i,t f i=c*t d i) ∧ (∀ e,r f e=c*r d e))
    (release : ∃ d,∀ e,0<r d e)
    (bad : ∀ d,(∃ i,t d i+(-u i+a-w)≤0) ∨ ∃ e,r d e+v e≤0) :
    ∃ μ Z,Law μ ∧ (∀ e,0≤Z e) ∧ (∀ d,mean μ (t d)+mean Z (r d)=0) ∧
      -mean μ u+a+mean Z v≤w := by
  let L := fun d => Sum.elim (t d) (r d)
  let h := Sum.elim (fun i => -u i+a-w) v
  have lin (s : Finset D) (p : s → ℝ) : ∃ d,∀ i,L d i=∑ j,p j*L j.val i := by
    obtain ⟨d,x,y⟩ := comb s p
    exact ⟨d,fun i => by cases i with | inl i => exact x i | inr e => exact y e⟩
  have sc (d : D) (c : ℝ) : ∃ f,∀ i,L f i=c*L d i := by
    obtain ⟨f,x,y⟩ := scale d c
    exact ⟨f,fun i => by cases i with | inl i => exact x i | inr e => exact y e⟩
  have miss (d : D) : ∃ i,L d i+h i≤0 := by
    rcases bad d with ⟨i,x⟩|⟨e,y⟩
    · exact ⟨Sum.inl i,x⟩
    exact ⟨Sum.inr e,y⟩
  obtain ⟨p,law,b,c⟩ := affineDual L h lin sc miss
  have tot := law.2
  simp only [mean,Fintype.sum_sum_type] at tot b c
  obtain ⟨μ,Z,m,n,g,k⟩ := normalize t r (fun i => -u i+a-w) v
    (fun i => p (.inl i)) (fun e => p (.inr e)) (fun i => law.1 _) (fun e => law.1 _)
    tot release c b
  refine ⟨μ,Z,m,n,g,?_⟩
  simp only [mean,mul_sub,mul_add,mul_neg,sum_sub_distrib,sum_add_distrib,
    sum_neg_distrib,←sum_mul,m.2,one_mul] at k
  unfold mean
  linarith

theorem separator (F : D → V → ℝ) (ε : ℝ) (pos : 0<ε)
    (mix : ∀ (u : Finset D) (p : u → ℝ), Law p → ∃ d,∀ i,F d i=∑ j,p j*F j.val i)
    (gap : ∀ d,∃ i,ε≤F d i) : ∃ p,Law p ∧ ∀ d,0<mean p (F d) := by
  let A := fun d i => ε-F d i
  have convex (u : Finset D) (p : u → ℝ) (law : Law p) :
      ∃ d,∀ i,A d i=∑ j,p j*A j.val i := by
    obtain ⟨d,h⟩ := mix u p law
    exact ⟨d,fun i => by simp only [A,h,mul_sub,sum_sub_distrib,←sum_mul,law.2,one_mul]⟩
  have bad (d : D) : ∃ i,A d i≤0 := by
    obtain ⟨i,h⟩ := gap d
    exact ⟨i,sub_nonpos.mpr h⟩
  obtain ⟨p,l,t⟩ := alternative _ convex bad
  refine ⟨p,l,fun d => ?_⟩
  have k := t d
  simp only [A,mean,mul_sub,sum_sub_distrib,←sum_mul,l.2,one_mul] at k
  unfold mean
  linarith

theorem P6separator (m : D → ℝ) (R : D → I → ℝ) (a ε : ℝ)
    (ep : 0<ε) (mn : ∀ d,0≤m d)
    (mix : ∀ (s : Finset D) (p : s → ℝ),Law p → ∃ d,m d=∑ j,p j*m j.val ∧
      ∀ i,R d i=∑ j,p j*R j.val i)
    (gap : ∀ d,a+ε≤m d ∨ ∃ i,ε≤R d i) :
    ∃ (θ : I → ℝ) (δ : ℝ), (∀ i,0≤θ i) ∧ 0<δ ∧
      ∀ d,a+δ≤m d+mean θ (R d) := by
  let A := fun d (i : Option I) => Option.elim i (a+ε-m d) (fun j => ε-R d j)
  have cv (s : Finset D) (p : s → ℝ) (l : Law p) :
      ∃ d,∀ i,A d i=∑ j,p j*A j.val i := by
    obtain ⟨d,h,t⟩ := mix s p l
    refine ⟨d,fun i => ?_⟩
    cases i <;> simp only [A,Option.elim,h,t,mul_sub,sum_sub_distrib,←sum_mul,l.2,one_mul]
  have miss (d : D) : ∃ i,A d i≤0 := by
    rcases gap d with h|⟨i,h⟩
    · exact ⟨none,sub_nonpos.mpr h⟩
    exact ⟨some i,sub_nonpos.mpr h⟩
  obtain ⟨w,hw,b⟩ := alternative A cv miss
  let t := ε/(2*(|a|+1))
  have tp : 0<t := by unfold t;positivity
  have small : t*a≤ε/2 := by
    have y : t*(|a|+1)=ε/2 := by unfold t;field_simp
    linarith [mul_le_mul_of_nonneg_left (le_abs_self a) tp.le]
  let k := w none+t
  have kp : 0<k := add_pos_of_nonneg_of_pos (hw.1 _) tp
  refine ⟨fun i => w (some i)/k,ε/2/k,fun i => div_nonneg (hw.1 _) kp.le,
    by positivity,fun d => ?_⟩
  have tot := hw.2
  rw [Fintype.sum_option] at tot
  have u := b d
  simp only [mean,Fintype.sum_option,A,Option.elim,mul_sub,sum_sub_distrib,←sum_mul] at u
  simp only [mean,div_mul_eq_mul_div,←sum_div]
  field_simp
  unfold k
  linarith [mul_nonneg tp.le (mn d),congrArg (fun x => x*ε) tot]

end AuditXXII
