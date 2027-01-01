import FullCost
noncomputable section
namespace BlockGate
open Finset Classical Exchange
variable {I V : Type} [Fintype I] [Fintype V]

def countVia (f : I → V) (w : I → ℝ) (v : V) :=
  ∑ i, if f i=v then w i else 0

theorem pushSum (f : I → V) (w : I → ℝ) (c : V → ℝ) :
    (∑ v,countVia f w v*c v)=∑ i,w i*c (f i) := by
  simp only [countVia,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem pushMass (f : I → V) (w : I → ℝ) :
    (∑ v,countVia f w v)=∑ i,w i := by simpa using pushSum f w (fun _ => 1)

omit [Fintype V] in
theorem pushBox (f : I → V) (w u : I → ℝ) (h : Box u w) :
    Box (countVia f u) (countVia f w) := by
  intro v
  exact ⟨sum_nonneg fun i _ => by split; exact (h i).1; exact le_rfl,
    sum_le_sum fun i _ => by split; exact (h i).2; exact le_rfl⟩

theorem pushEnergy (f : I → V) (D : V → V → ℝ) (w : I → ℝ) :
    Q D (countVia f w)=Q (fun i j => D (f i) (f j)) w := by
  unfold Q B dot
  rw [pushSum]
  have e (i : I) : deg D (countVia f w) (f i) =
      deg (fun i j => D (f i) (f j)) w i := by
    simpa [deg,mul_comm] using pushSum f w (D (f i))
  simp only [e]

theorem dilation (D : V → V → ℝ) (w : V → ℝ) (r : ℝ) :
    Q D (fun i => r*w i)=r^2*Q D w := by
  have e (i : V) : deg D (fun i => r*w i) i=r*deg D w i := by
    unfold deg
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold Q B dot
  rw [←mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [e]; ring

def extend (D : V → V → ℝ) (R : I → Finset V) : V ⊕ I → V ⊕ I → ℝ
  | .inl i, .inl j => D i j
  | .inl i, .inr j => mark (R j) i
  | .inr j, .inl i => mark (R j) i
  | .inr _, .inr _ => 0

theorem extendCost (D : V → V → ℝ) (R : I → Finset V) (s : V → ℝ) (z : I → ℝ) :
    Q (extend D R) (Sum.elim s z)=cost D (loadRow R z) s := by
  have e : (∑ i,z i*(∑ v,mark (R i) v*s v))=dot s (loadRow R z) := by
    simp only [dot,loadRow,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
  simp only [Q,B,dot,deg,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,extend,zero_mul,
    sum_const_zero,mul_zero,add_zero,mul_add,sum_add_distrib]
  rw [e]
  have a : (∑ v,s v*(∑ i,mark (R i) v*z i))=dot s (loadRow R z) := by
    simp [dot,loadRow,mul_comm]
  rw [a]
  unfold cost Q B dot deg
  ring

end BlockGate
