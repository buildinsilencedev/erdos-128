import Fields
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

theorem mono (G : Graph V) {u v : V → ℝ} (an : 0 ≤ a) (bn : 0 ≤ b)
    (au : a ≤ u) (bv : b ≤ v) : E G a b ≤ E G u v :=
  sum_le_sum fun i _ => mul_le_mul (au i) (Dmono G bv i) (D0 G bn i) (an.trans au i)

theorem massBound (G : Graph V) (an : 0 ≤ a) (bn : 0 ≤ b) :
    0 ≤ E G a b ∧ E G a b ≤ M a*M b :=
  ⟨sum_nonneg fun i _ => mul_nonneg (an i) (D0 G bn i),Ebound an fun i _ => Dle G bn i⟩

def Sub (a b u v : V → ℝ) (R : V → Prop) :=
  0 ≤ u ∧ u ≤ cut R a ∧ 0 ≤ v ∧ v ≤ cut R b ∧ M u = M v

theorem legal {u v : V → ℝ} {R : V → Prop}
    (h : Exchange.Legal (matrix G) s (w-s) a b) (sub : Sub a b u v R) :
    Exchange.Legal (matrix G) s (w-s) u v := by
  obtain ⟨un,ua,vn,vb,e⟩ := sub
  have f := ua.trans (cutle R (show 0 ≤ a from fun i => (h.left i).1))
  have g := vb.trans (cutle R (show 0 ≤ b from fun i => (h.right i).1))
  exact ⟨fun i => ⟨un i,(f i).trans (h.left i).2⟩,fun i => ⟨vn i,(g i).trans (h.right i).2⟩,
    e,fun i j hi hj => h.ia i j (ne_of_gt ((lt_of_le_of_ne (un i) (Ne.symm hi)).trans_le (f i)))
      (ne_of_gt ((lt_of_le_of_ne (un j) (Ne.symm hj)).trans_le (f j))),
    fun i j hi hj => h.ib i j (ne_of_gt ((lt_of_le_of_ne (vn i) (Ne.symm hi)).trans_le (g i)))
      (ne_of_gt ((lt_of_le_of_ne (vn j) (Ne.symm hj)).trans_le (g j)))⟩

theorem tails {u v : V → ℝ} {R : V → Prop} (an : 0 ≤ a) (bn : 0 ≤ b)
    (sub : Sub a b u v R) (K : ℕ) (r : V → ℝ) (j : Fin (K+1)) :
    Hist.tailMass K r (u+v) j ≤ Hist.tailMass K r (a+b) j := by
  apply sum_le_sum
  intro i _
  split
  · exact add_le_add ((sub.2.1.trans (cutle _ an)) i) ((sub.2.2.2.1.trans (cutle _ bn)) i)
  exact le_rfl

theorem orient (G : Graph V) {a₀ b₀ : V → ℝ} (an : 0 ≤ a₀) (bn : 0 ≤ b₀)
    (ua : a₀ ≤ a) (vb : b₀ ≤ b) (h : M a₀ ≤ M b₀) :
    ∃ u v, 0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ M u = M v ∧
      0 ≤ E G u v ∧ E G a₀ b₀ * min (M a) (M b₀) ≤ E G u v * M b₀ := by
  let m := min (M a) (M b₀)
  have low : M a₀ ≤ m := le_min (Mmono ua) h
  have hi : m ≤ M b₀ := min_le_right _ _
  obtain ⟨d,dn,du,dm⟩ := thin (sub_nonneg.mpr ua) (sub_nonneg.mpr low)
    (by rw [Msub]; exact sub_le_sub (min_le_left _ _) le_rfl)
  by_cases z : M b₀ = 0
  · refine ⟨0,0,le_rfl,an.trans ua,le_rfl,bn.trans vb,rfl,(massBound G le_rfl le_rfl).1,?_⟩
    rw [z,min_eq_right (M0 (an.trans ua)),mul_zero,mul_zero]
  let f := m/M b₀
  have bp := lt_of_le_of_ne (M0 bn) (Ne.symm z)
  have fp : 0 ≤ f := div_nonneg ((M0 an).trans low) bp.le
  obtain ⟨vn,vl⟩ := scale01 bn fp ((div_le_iff₀ bp).mpr (by simpa using hi))
  have un : 0 ≤ a₀+d := add_nonneg an dn
  refine ⟨a₀+d,f • b₀,un,?_,vn,vl.trans vb,?_,(massBound G un vn).1,?_⟩
  · exact add_le_of_le_sub_left du
  · rw [Madd,dm,Mscale,show f*M b₀=m from div_mul_cancel₀ _ z]; ring
  rw [Esymm G (a₀+d),Escale,Esymm G b₀, mul_comm f, mul_assoc, show f*M b₀=m from div_mul_cancel₀ _ z]
  exact mul_le_mul_of_nonneg_right (mono G an bn (le_add_of_nonneg_right dn) le_rfl)
    ((M0 an).trans low)

end Joint
