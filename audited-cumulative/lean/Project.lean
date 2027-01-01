import Mathlib.Algebra.BigOperators.Field
import PrefixSum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Ring.Real
noncomputable section
namespace MomentX
open Finset Classical
variable {V : Type} [Fintype V]

def clip (x : ℝ) := max 0 (min 1 x)
def half (w s : V → ℝ) := (∀ i,0 ≤ s i ∧ s i ≤ 1) ∧ (∑ i,w i*s i)=1/2

theorem clipBox (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem bias {w : V → ℝ} (hw : Law w) (f : V → ℝ) :
    ∃ b : ℝ,half w (fun i => clip (f i+b)) := by
  let H := fun b : ℝ => ∑ i,w i*clip (f i+b)
  have c : Continuous H := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_const.max
      (continuous_const.min (continuous_const.add continuous_id)))
  let M := ∑ i,|f i|
  have a (i) : |f i| ≤ M := single_le_sum (f:=fun j => |f j|) (fun j _ => abs_nonneg _) (mem_univ i)
  have lo (i) : clip (f i+ -M)=0 := by
    unfold clip
    exact max_eq_left ((min_le_right _ _).trans (by linarith [(abs_le.mp (a i)).2]))
  have hi (i) : clip (f i+(M+1))=1 := by
    unfold clip
    rw [min_eq_left (by linarith [(abs_le.mp (a i)).1]),max_eq_right zero_le_one]
  have z : H (-M)=0 := by simp [H,lo]
  have o : H (M+1)=1 := by simp [H,hi,hw.2]
  obtain ⟨b,h⟩ := intermediate_value_univ (-M) (M+1) c
    (show (1/2 : ℝ) ∈ Set.Icc (H (-M)) (H (M+1)) by rw [z,o]; constructor <;> norm_num)
  exact ⟨b,fun _ => clipBox _,h⟩

theorem vi (x u : ℝ) (h : 0 ≤ u ∧ u ≤ 1) :
    (x-clip x)*(u-clip x) ≤ 0 := by
  unfold clip
  rcases le_total x 0 with a|a
  · rw [max_eq_left ((min_le_right _ _).trans a)]
    simpa using mul_nonpos_of_nonpos_of_nonneg a h.1
  rw [max_eq_right (le_min zero_le_one a)]
  rcases le_total x 1 with b|b
  · rw [min_eq_right b]; simp
  rw [min_eq_left b]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b) (sub_nonpos.mpr h.2)

def term (s f t : ℝ) := f*(t-s)+(s^2-t^2)/2
def val (w s f t : V → ℝ) := ∑ i,w i*term (s i) (f i) (t i)

theorem change (w s f t u g : V → ℝ) (hw : Law w) (ht : half w t) (hu : half w u)
    (b : ℝ) (e : ∀ i,t i=clip (f i+b)) (m : ℝ) :
    val w s (f+g) u ≤ val w s f t+
      (∑ i,w i*(g i*(t i-s i)))+(∑ i,w i*(g i-m)^2)/2 := by
  have h (i) : term (s i) ((f+g) i) (u i) ≤ term (s i) (f i) (t i)+
      g i*(t i-s i)+(g i-m)^2/2+(m-b)*(u i-t i) := by
    have l := vi (f i+b) (u i) (hu.1 i)
    rw [←e] at l
    simp only [term,Pi.add_apply]
    linarith only [l,sq_nonneg (g i-m-(u i-t i))]
  have a := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i)
  have k (i) : w i*((m-b)*(u i-t i))=(m-b)*(w i*u i-w i*t i) := by ring
  simp only [mul_add,k,sum_add_distrib,←mul_sum,sum_sub_distrib,hu.2,ht.2,
    ←mul_div_assoc,←sum_div] at a
  unfold val
  linarith

theorem optimal (w s f t u : V → ℝ) (hw : Law w) (ht : half w t) (hu : half w u)
    (b : ℝ) (e : ∀ i,t i=clip (f i+b)) : val w s f u ≤ val w s f t := by
  simpa using change w s f t u 0 hw ht hu b e 0

theorem start (w s t : V → ℝ) (hw : Law w) (hs : half w s) (ht : half w t) :
    val w s 0 t ≤ 1/8 := by
  have a := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (show term (s i) ((0 : V → ℝ) i) (t i) ≤ (s i-t i)/2+1/8 by
      simp only [term,Pi.zero_apply]
      nlinarith [(hs.1 i).1,(hs.1 i).2,sq_nonneg (t i-1/2)]) (hw.1 i)
  simp only [mul_add,←mul_div_assoc,mul_one,mul_sub,sum_add_distrib,←sum_div,
    sum_sub_distrib,hs.2,ht.2,hw.2] at a
  unfold val
  linarith

theorem uniqueMass (w t u : V → ℝ) (hw : Law w) (ht : half w t) (hu : half w u)
    (ord : ∀ i,t i ≤ u i) (i : V) : w i*t i=w i*u i := by
  have e := single_le_sum (s:=univ) (f:=fun j => w j*u j-w j*t j)
    (fun j _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (ord j) (hw.1 j))) (mem_univ i)
  rw [sum_sub_distrib,ht.2,hu.2] at e
  exact le_antisymm (mul_le_mul_of_nonneg_left (ord i) (hw.1 i)) (by linarith)

end MomentX
