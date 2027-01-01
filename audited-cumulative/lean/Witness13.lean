import Chord13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem neighborhood (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (C X Y : V → ℝ) (nc : ∀ i,0≤C i) (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (pos : 0<mass (C+X)) :
    ∃ I : V → ℝ,(∀ i,0≤I i ∧ I i≤(C+X) i) ∧ Q A I=0 ∧
      B A X Y≤mass Y*mass I ∧ ∀ i,T A (C+X) i≤mass I := by
  have ne : (univ : Finset V).Nonempty := by
    by_contra h
    unfold mass at pos
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at pos
    exact lt_irrefl _ pos
  obtain ⟨i,_,mx⟩ := exists_max_image univ (T A (C+X)) ne
  let I := fun j => A i j*(C+X) j
  refine ⟨I,fun j => ?_,?_,?_,fun j => mx j (mem_univ j)⟩
  · unfold I
    rcases bi i j with e|e <;>simp [e,add_nonneg (nc j) (nx j)]
  · have a (j k) : I j*(A j k*I k)=0 := by
      unfold I
      rcases bi i j with e|e <;>rcases bi i k with f|f <;>rcases bi j k with g|g <;>
        first | exact (tf i j k e f g).elim | simp [e,f,g]
    simp only [Q,B,T,mul_sum,a,sum_const_zero,zero_div]
  have e : B A Y (C+X) ≤ mass Y*mass I := by
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mx j (mem_univ j)) (ny j)
  rw [badd] at e
  rw [symmetry s X Y]
  linarith [bn (A:=A) (fun i j => by rcases bi i j with g|g <;>simp [g]) ny nc]

theorem proportional {C X Y : V → ℝ} {u v M : ℝ} (up : 0<u) (vp : 0<v)
    (un : u≤M) (vn : v≤M) (xm : mass X=M) (h : mass (C+X)=1/2+v)
    (l : mass (C+Y)=1/2-u) (nc : ∀ i,0≤C i) (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (cap : ∀ i,C i+X i+Y i≤W i) :
    ok W (step (C+X) X (-v/M)) ∧ ok W (step (C+Y) X (u/M)) := by
  have p := up.trans_le un
  have a : 0≤u/M := by positivity
  have b : 0≤v/M := by positivity
  have c : u/M≤1 := (div_le_iff₀ p).mpr (by linarith)
  have d : v/M≤1 := (div_le_iff₀ p).mpr (by linarith)
  refine ⟨⟨fun i => ?_,?_⟩,⟨fun i => ?_,?_⟩⟩
  · simp only [step,Pi.add_apply,neg_div]
    constructor <;> linarith [nc i,ny i,cap i,mul_nonneg b (nx i),mul_le_mul_of_nonneg_right d (nx i)]
  · rw [stepMass,xm,h,div_mul_cancel₀ _ p.ne'];ring
  · simp only [step,Pi.add_apply]
    constructor <;> linarith [nc i,ny i,cap i,mul_nonneg a (nx i),mul_le_mul_of_nonneg_right c (nx i)]
  rw [stepMass,xm,l,div_mul_cancel₀ _ p.ne'];ring

theorem thirdLegal {I H : V → ℝ} {v : ℝ} (vp : 0<v) (h : mass H=1/2+v)
    (cap : ∀ i,H i≤W i) (sub : ∀ i,0≤I i ∧ I i≤H i) (a : mass I<1/2) :
    ok W (step I (H-I) (1-v/(1/2+v-mass I))) := by
  have p : 0<1/2+v-mass I := by linarith
  have b : 0≤v/(1/2+v-mass I) := by positivity
  have c : v/(1/2+v-mass I)≤1 := (div_le_iff₀ p).mpr (by linarith)
  constructor
  · intro i
    have n := sub_nonneg.mpr (sub i).2
    simp only [step,Pi.sub_apply]
    constructor <;> linarith [(sub i).1,cap i,mul_nonneg b n,mul_le_mul_of_nonneg_right c n]
  have e : mass (H-I)=1/2+v-mass I := by simp [mass,sum_sub_distrib] at *;linarith
  rw [stepMass,e,sub_mul,div_mul_cancel₀ _ p.ne']
  ring

end AuditXIII
