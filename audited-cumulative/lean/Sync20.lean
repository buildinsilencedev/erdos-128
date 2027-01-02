import ConeLaw
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXX
open Finset Classical Filter Topology
set_option maxHeartbeats 2000000
variable {V E : Type} [Fintype V] [Fintype E]

variable {I : Type} [Fintype I]
theorem zeroEach (p f : I → ℝ) (np : ∀ i,0≤p i) (nf : ∀ i,0≤f i)
    (zero : ∑ i,p i*f i=0) (i : I) (hp : 0<p i) : f i=0 := by
  have h := single_le_sum (f:=fun j => p j*f j)
    (fun j _ => mul_nonneg (np j) (nf j)) (mem_univ i)
  by_contra ne
  linarith [mul_pos hp (lt_of_le_of_ne (nf i) (Ne.symm ne))]

theorem exactEdge (p l x y : I → ℝ) (np : ∀ i,0≤p i) (lp : ∀ i,0<l i)
    (box : ∀ i,(0≤x i ∧ x i≤1) ∧ (0≤y i ∧ y i≤1))
    (co : ∑ i,p i*(x i*y i)=0)
    (weighted : ∑ i,p i*(l i*(1-x i-y i))=0) :
    ∀ i,0<p i → (x i=1 ∧ y i=0) ∨ (x i=0 ∧ y i=1) := by
  have h := zeroEach p _ np (fun i => mul_nonneg (box i).1.1 (box i).2.1) co
  have z : ∑ i,p i*(l i*((1-x i)*(1-y i)))=0 := by
    rw [←weighted]
    apply sum_congr rfl
    intro i _
    rcases (np i).eq_or_lt with a|a
    · rw [←a];ring
    rcases mul_eq_zero.mp (h i a) with b|b <;> rw [b] <;> ring
  have d := zeroEach p _ np (fun i => mul_nonneg (lp i).le
    (mul_nonneg (sub_nonneg.mpr (box i).1.2) (sub_nonneg.mpr (box i).2.2))) z
  intro i u
  have e := (mul_eq_zero.mp (d i u)).resolve_left (lp i).ne'
  rcases mul_eq_zero.mp e with a|a <;> rcases mul_eq_zero.mp (h i u) with b|b
  · linarith
  · exact Or.inl ⟨by linarith,b⟩
  · exact Or.inr ⟨b,by linarith⟩
  linarith

omit [Fintype V] [Fintype E] in
theorem synchronize [Nonempty E] (a b : E → V) (side : V → Prop)
    (cross : ∀ e,side (a e) ∧ ¬side (b e))
    (conn : ∀ S : V → Prop,(∀ e,S (a e) ↔ S (b e)) → ∀ i j,S i → S j)
    (x : V → ℝ) (edge : ∀ e,(x (a e)=1 ∧ x (b e)=0) ∨ (x (a e)=0 ∧ x (b e)=1)) :
    (∀ i,x i=if side i then 1 else 0) ∨ (∀ i,x i=if side i then 0 else 1) := by
  let e := Classical.arbitrary E
  rcases edge e with h|h
  · left
    intro j
    refine conn (fun i => x i=if side i then 1 else 0) ?_ (a e) j (by simp [(cross e).1,h.1])
    intro k
    rcases edge k with z|z <;> simp [(cross k).1,(cross k).2,z.1,z.2]
  right
  intro j
  refine conn (fun i => x i=if side i then 0 else 1) ?_ (a e) j (by simp [(cross e).1,h.1])
  intro k
  rcases edge k with z|z <;> simp [(cross k).1,(cross k).2,z.1,z.2]

theorem ratioImpossible (l t c L : ℝ) (lp : 0<l) (tp : 1<t)
    (eq : L=2*c+t*l) (upper : L≤l) (row : 0≤c ∨ c+t*l≤L) : False := by
  rcases row with h|h <;> linarith [mul_lt_mul_of_pos_right tp lp]

theorem N2 (L c σ l M : ℝ)
    (sum : L/2=c+σ*l/2+2*M) : L=2*c+σ*l+4*M := by linarith

theorem errorEdge (x y l : ℝ) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hl : 0≤l ∧ l≤1/4) :
    l*|x+y-1|≤l-l*x-l*y+x*y/2 := by
  have u := mul_le_mul_of_nonneg_right hl.2 (mul_nonneg hx.1 hy.1)
  rcases le_total (x+y-1) 0 with a|a
  · rw [abs_of_nonpos a];linarith [mul_nonneg hx.1 hy.1]
  rw [abs_of_nonneg a]
  linarith [mul_nonneg hl.1 (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2))]

theorem propagate (x y a b E d : ℝ) (op : a+b=1)
    (old : |x-a|≤E) (edge : |x+y-1|≤d) : |y-b|≤E+d := by
  rw [abs_le] at old edge ⊢
  constructor <;> linarith [old.1,old.2,edge.1,edge.2]

theorem N3 (d b R M : ℝ) (dn : 0≤d) (db : d≤b) (bu : b≤1/16)
    (rn : 0≤R) (mn : 0≤M)
    (cases : d≤M ∨ 4*b*d≤(R/2+1/4)*M ∨ d*(d-4*M)≤(R/2+1/4)*M) :
    d^2/(1+R)≤M := by
  rw [div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_right (db.trans bu) mn
  have z := mul_nonneg rn mn
  rcases cases with h|h|h
  · linarith [mul_le_mul_of_nonneg_left h dn]
  · linarith [mul_le_mul_of_nonneg_left db dn,sq_nonneg d]
  linarith

theorem N4 (C m : E → ℝ) (w M : ℝ) (wp : 0<w) (cw : ∀ e,0≤C e)
    (lo : ∀ e,w≤m e) (cap : ∑ e,m e*C e≤M) : (∑ e,C e)≤M/w := by
  rw [le_div_iff₀ wp,sum_mul]
  refine le_trans (sum_le_sum fun i _ => ?_) cap
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (lo i) (cw i)

theorem massFloor (b w : ℝ) (wn : 0≤w) (wu : w≤2/5)
    (cost : b≤1/50*(1-w)^2+w/5) : 125/21*(b-1/50)≤w := by
  linarith [mul_le_mul_of_nonneg_left wu wn]

theorem N5 (w d R M : ℝ) (_wp : 0<w) (rn : 0≤R)
    (tree : R≤4/w+1/(2*w^2)) (lower : d^2/(1+R)≤M) :
    d^2/(1+4/w+1/(2*w^2))≤M := by
  exact (div_le_div_of_nonneg_left (sq_nonneg d) (by positivity : 0<1+R) (by linarith)).trans lower

open ExactLaw

theorem N1 {D : Type} (T : D → I → ℝ) (H : D → ℝ)
    (mix : ∀ (u : Finset D) (z : u → ℝ), (∀ i,0≤z i) → ∃ d : D,
      H d=∑ i,z i*H i.val ∧ ∀ j,T d j=∑ i,z i*T i.val j)
    (noGain : ∀ d,H d<0 → ∃ j,T d j≤0)
    (f g e : D) (chart : ∀ j,T f j=1) (reverse : ∀ j,T g j= -1)
    (opp : H g= -H f) (reduce : H e<0) :
    ∃ (p : I → ℝ) (σ : ℝ),Law p ∧ 0<σ ∧ σ*H f=1 ∧ ∀ d,mean p (T d)≤σ*H d := by
  let A := fun d (i : Option I) => Option.elim i (-H d) (T d)
  have alt (u : Finset D) (z : u → ℝ) (hz : ∀ j,0≤z j) :
      ∃ j,∑ i,z i*A i.val j≤0 := by
    obtain ⟨d,h,t⟩ := mix u z hz
    rcases le_or_gt 0 (H d) with b|b
    · refine ⟨none,?_⟩
      simp only [A,Option.elim,mul_neg,sum_neg_distrib]
      linarith
    obtain ⟨i,a⟩ := noGain d b
    exact ⟨some i,by change (∑ j,z j*T j.val i)≤0;rw [←t];exact a⟩
  obtain ⟨w,hw,h⟩ := separate A alt
  let m := ∑ i,w (some i)
  have tot : w none+m=1 := by simpa [m,Fintype.sum_option] using hw.2
  have n : 0≤m := sum_nonneg fun i _ => hw.1 _
  have val (d : D) : (∑ i,w (some i)*T d i)≤w none*H d := by
    have v := h d
    rw [mean,Fintype.sum_option] at v
    change w none*(-H d)+(∑ i,w (some i)*T d i)≤0 at v
    linarith
  have a := val f
  have b := val g
  simp only [chart,mul_one] at a
  simp only [reverse,mul_neg_one,sum_neg_distrib,opp] at b
  change m≤_ at a
  change -m≤_ at b
  have wn : 0<w none := by
    rcases (hw.1 none).eq_or_lt with l|l
    · rw [←l] at a;linarith
    exact l
  have mp : 0<m := by
    by_contra! z
    have zero (i : I) : w (some i)=0 :=
      le_antisymm ((single_le_sum (f:=fun j => w (some j)) (fun j _ => hw.1 _) (mem_univ i)).trans z) (hw.1 _)
    have v := val e
    simp only [zero,zero_mul,sum_const_zero] at v
    exact (mul_neg_of_pos_of_neg wn reduce).not_ge v
  refine ⟨fun i => w (some i)/m,w none/m,⟨fun i => div_nonneg (hw.1 _) mp.le,?_⟩,
    div_pos wn mp,?_,fun d => ?_⟩
  · rw [←sum_div];exact div_self mp.ne'
  · rw [div_mul_eq_mul_div,div_eq_iff mp.ne'];linarith
  simp only [mean,div_mul_eq_mul_div,←sum_div]
  exact div_le_div_of_nonneg_right (val d) mp.le

theorem N1rate (p C : I → ℝ) (D σ w : ℝ) (_law : Law p) (wp : 0<w)
    (test : mean p (fun i => -w*C i)≤σ*(-w*D)) : σ*D≤mean p C := by
  unfold mean at *
  simp only [←mul_assoc] at test
  have h : (∑ i,p i * -w * C i)= -w*(∑ i,p i*C i) := by
    rw [mul_sum];exact sum_congr rfl fun i _ => by ring
  rw [h] at test
  exact le_of_mul_le_mul_left (by linarith : w*(σ*D)≤w*(∑ i,p i*C i)) wp

theorem residual (p l x y J : I → ℝ) (a b d M w : ℝ)
    (C m : E → ℝ) (law : Law p)
    (bounds : ∀ i, 0≤l i ∧ l i≤1/4 ∧ 0≤J i)
    (tree : ∀ e,w≤m e ∧ 0≤C e) (wp : 0<w)
    (cap : ∑ e,m e*C e≤M)
    (err : mean p (fun i => l i*y i) ≤ ∑ e,(4*M+C e/2))
    (paid : mean p J ≤ M)
    (point : ∀ i, d*x i ≤ y i/2+J i)
    (cases : d≤M ∨ 4*b≤mean p (fun i => l i*x i) ∨
        d-4*M≤mean p (fun i => l i*x i))
    (dn : 0≤d) (db : d≤b) (bu : b≤1/16)
    (size : 4*(Fintype.card E : ℝ)≤a) :
    d^2/(1+(a+1/(2*w)))≤M := by
  have mn : 0≤M := le_trans (sum_nonneg fun i _ =>
    mul_nonneg (law.1 i) (bounds i).2.2) paid
  have a0 : 0≤a := le_trans (by positivity) size
  apply N3 d b _ M dn db bu (by positivity) mn
  have h := N4 C m w M wp (fun e => (tree e).2) (fun e => (tree e).1) cap
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_div] at err
  have e : mean p (fun i => l i*y i)≤(a+1/(2*w))*M := by
    have t : 1/(2*w)*M=M/w/2 := by field_simp
    rw [add_mul,t]
    linarith [mul_le_mul_of_nonneg_right size mn]
  have av : d*mean p (fun i => l i*x i) ≤ mean p (fun i => l i*y i)/2+mean p J/4 := by
    unfold mean
    rw [mul_sum,sum_div,sum_div,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have u := mul_le_mul_of_nonneg_left (point i) (bounds i).1
    have v := mul_le_mul_of_nonneg_right (bounds i).2.1 (bounds i).2.2
    have z : d*(l i*x i)≤l i*y i/2+J i/4 := by linarith
    linarith [mul_le_mul_of_nonneg_left z (law.1 i)]
  rcases cases with t|t|t
  · exact Or.inl t
  · exact Or.inr (Or.inl (by linarith [mul_le_mul_of_nonneg_left t dn]))
  exact Or.inr (Or.inr (by linarith [mul_le_mul_of_nonneg_left t dn]))

end AuditXX
