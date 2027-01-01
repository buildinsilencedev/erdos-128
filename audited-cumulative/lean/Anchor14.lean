import Edges14
import A.Expansion
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem smallIndependent (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (nw : ∀ i,0≤W i) (mw : mass W=1)
    (fail : ∀ y,ok W y → 1/50<Q A y)
    (I : V → ℝ) (ni : ∀ i,0≤I i) (cap : ∀ i,I i≤W i) (ind : Q A I=0) :
    mass I<2/5 := by
  let G : AstraA.Graph V := ⟨fun i j => A i j=1,fun {i j} h => (s j i).trans h,fun {_ _ _} => tf _ _ _⟩
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have eq (y : V → ℝ) : Q A y=AstraA.Q G y := by
    have h (i) : T A y i=AstraA.D G y i := by
      refine sum_congr rfl fun j _ => ?_
      rcases bi i j with e|e <;>simp [G,AstraA.cut,e]
    simp [Q,B,h,AstraA.Q,AstraA.E]
  obtain ⟨a,m⟩ := AstraA.existsMaxI G (w:=W) nw
  have h : AstraA.Fail G W := by
    rintro ⟨y,n,c,b,d⟩
    exact (fail y ⟨fun i => ⟨n i,c i⟩,b⟩).not_ge ((eq y).trans_le d)
  refine lt_of_le_of_lt (m.2 I ni cap ?_) (AstraA.bounds m mw nw h).2
  intro i j p q e
  have g : A i j=1 := e
  linarith [emptyEdge ab ni ind p q]

theorem betaCap (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (nw : ∀ i,0≤W i) (mw : mass W=1) (β : ℝ)
    (best : ∀ y,ok W y → β≤Q A y) : β≤1/20 := by
  by_contra! p
  have b (i) : T A W i≤2/5 := by
    let I := fun j => A i j*W j
    have r (j) : 0≤I j ∧ I j≤W j := by rcases bi i j with h|h <;>simp [I,h,nw j]
    have z (j k) : I j*(A j k*I k)=0 := by
      unfold I
      rcases bi i j with e|e <;>rcases bi i k with f|f <;>rcases bi j k with g|g <;>
        first | exact (tf i j k e f g).elim | simp [e,f,g]
    exact (smallIndependent s bi tf nw mw (fun y h => by linarith [best y h])
      I (fun j => (r j).1) (fun j => (r j).2) (by simp only [Q,B,T,mul_sum,z,sum_const_zero,zero_div])).le
  have e : B A W W≤mass W*(2/5) := by
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) (nw i)
  have t : ok W (step (0:V → ℝ) W (1/2)) := by
    refine ⟨fun i => ?_,?_⟩
    · simp only [step,Pi.zero_apply];constructor <;>linarith [nw i]
    rw [stepMass,mw];simp [mass]
  have d := best _ t
  rw [stepQ s] at d
  simp [Q,B,T] at d
  rw [mw] at e
  unfold B T at e
  linarith

end AuditXIV
