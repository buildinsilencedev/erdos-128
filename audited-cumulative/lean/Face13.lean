import Witness13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {X C Y y : V → ℝ}

def unit (i : V) (j : V) : ℝ := if j=i then 1 else 0
theorem Tunit (A : V → V → ℝ) (i j : V) : T A (unit i) j=A j i := by simp [T,unit]
theorem Tadd (A : V → V → ℝ) (x y : V → ℝ) (i : V) :
    T A (x+y) i=T A x i+T A y i := by simp [T,mul_add,sum_add_distrib]
theorem Tstep (A : V → V → ℝ) (x y : V → ℝ) (t : ℝ) (i : V) :
    T A (step x y t) i=T A x i+t*T A y i := by
  simp only [T,step,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
theorem Tn (ab : ∀ i j,0≤A i j) (nx : ∀ i,0≤X i) (i : V) :
    0≤T A X i := sum_nonneg fun j _ => mul_nonneg (ab i j) (nx j)
theorem zeroT (ab : ∀ i j,0≤A i j) (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (z : B A X Y=0) {i : V} (p : 0<X i) : T A Y i=0 :=
  (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s:=univ)
    (fun i _ => mul_nonneg (nx i) (Tn ab ny i))).mp z i (mem_univ _))).resolve_left p.ne'
theorem emptyEdge (ab : ∀ i j,0≤A i j) (nx : ∀ i,0≤X i) (z : Q A X=0)
    {i j : V} (pi : 0<X i) (pj : 0<X j) : A i j=0 := by
  have e := zeroT ab nx nx (by unfold Q at z;linarith) pi
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s:=univ)
    (fun j _ => mul_nonneg (ab i j) (nx j))).mp e j (mem_univ _))).resolve_right pj.ne'

theorem donor (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j) (diag : ∀ i,A i i=0)
    (v : ok W y) (best : ∀ z,ok W z → Q A y≤Q A z)
    {i j : V} (p : 0<y i) (q : y j<W j) : T A y i≤T A y j := by
  by_cases e : i=j
  · rw [e]
  let t := min (y i) (W j-y j)
  have tp := lt_min p (sub_pos.mpr q)
  let r := unit j-unit i
  have v' : ok W (step y r t) := by
    refine ⟨fun k => ?_,?_⟩
    · by_cases a : k=i
      · subst k
        simp [step,r,unit,e]
        have l : t≤y i := min_le_left _ _
        change 0<t at tp
        constructor <;> linarith [(v.1 i).2]
      by_cases b : k=j
      · subst k
        simp [step,r,unit,Ne.symm e]
        have l : t≤W j-y j := min_le_right _ _
        change 0<t at tp
        constructor <;> linarith [(v.1 j).1]
      simpa [step,r,unit,a,b] using v.1 k
    rw [stepMass,v.2,show mass r=0 by simp [mass,r,unit,sum_sub_distrib]]
    ring
  have f (u : V → ℝ) : B A r u=T A u j-T A u i := by simp [B,r,unit,sub_mul,sum_sub_distrib]
  have d (k) : T A r k=A k j-A k i := by simp [T,r,unit,mul_sub,sum_sub_distrib]
  have g : Q A r≤0 := by unfold Q;rw [f,d,d,diag,diag];linarith [ab i j,ab j i]
  have k := best _ v'
  rw [stepQ s,f] at k
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (by linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) g] : 0≤t*(T A y j-T A y i)) tp)

theorem flat (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j) (diag : ∀ i,A i i=0)
    (nx : ∀ i,0≤X i) (z : Q A X=0) (t : ℝ)
    (v : ok W (step y X t)) (best : ∀ w,ok W w → Q A (step y X t)≤Q A w)
    (partialX : ∀ i,0<X i → 0<step y X t i ∧ step y X t i<W i)
    {i j : V} (p : 0<X i) (q : 0<X j) : T A y i=T A y j := by
  have a := donor s ab diag v best (partialX i p).1 (partialX j q).2
  have b := donor s ab diag v best (partialX j q).1 (partialX i p).2
  have d : B A X X=0 := by unfold Q at z;linarith
  have f := le_antisymm a b
  simpa only [Tstep,zeroT ab nx nx d p,zeroT ab nx nx d q,mul_zero,add_zero] using f

end AuditXIII
