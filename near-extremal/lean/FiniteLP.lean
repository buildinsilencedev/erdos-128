import Columns
namespace Exchange
open Finset Classical
noncomputable section
variable {V K : Type*} [Fintype V] [Fintype K] {A : V → V → ℝ} {s t a b : Vec V}

noncomputable instance colType (A : V → V → ℝ) (s t : Vec V) : Fintype (Column A s t) :=
  @Fintype.ofFinite _ (finite_columns A s t)

def ca (c : Column A s t) := c.val.1
def cb (c : Column A s t) := c.val.2
def val (u : Vec (Column A s t)) (f : Column A s t → ℝ) := ∑ c, u c * f c

theorem combine_val (u v : Vec (Column A s t)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (f : Column A s t → ℝ) :
    (x+y)*val (fun c => (y*u c + x*v c)/(x+y)) f = y*val u f + x*val v f := by
  unfold val
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have hh := add_pos hx hy
  field_simp

theorem decompose (m : Mix A s t a b) :
    ∃ u : Vec (Column A s t), (∀ c, 0 ≤ u c) ∧ val u (fun _ => 1) = 1 ∧
      (∀ i, val u (fun c => ca c i) = a i) ∧ (∀ i, val u (fun c => cb c i) = b i) ∧
      B A a b ≤ val u (fun c => B A (ca c) (cb c)) := by
  induction m with
  | leaf a b e h =>
    let j : Column A s t := ⟨(a,b),e,h⟩
    have H (f : Column A s t → ℝ) : val (fun c => if c = j then 1 else 0) f = f j := by
      unfold val
      rw [sum_eq_single j]
      · simp
      · intro k _ hn; simp [hn]
      · simp
    refine ⟨fun c => if c = j then 1 else 0,?_,H _,fun _ => H _,fun _ => H _,(H (fun c => B A (ca c) (cb c))).ge⟩
    intro c
    dsimp only
    split <;> norm_num
  | split a b a₁ b₁ a₂ b₂ x y hx hy ea eb g _ _ ih jh =>
    obtain ⟨u,hu,eu,ua,ub,gu⟩ := ih
    obtain ⟨v,hv,ev,va,vb,gv⟩ := jh
    refine ⟨fun c => (y*u c + x*v c)/(x+y),?_,?_,?_,?_,?_⟩
    · exact fun c => div_nonneg (add_nonneg (mul_nonneg hy.le (hu c))
        (mul_nonneg hx.le (hv c))) (add_pos hx hy).le
    · apply mul_left_cancel₀ (add_pos hx hy).ne'
      rw [combine_val u v hx hy,eu,ev]
      ring
    · intro i
      apply mul_left_cancel₀ (add_pos hx hy).ne'
      rw [combine_val u v hx hy,ua,va,ea]
    · intro i
      apply mul_left_cancel₀ (add_pos hx hy).ne'
      rw [combine_val u v hx hy,ub,vb,eb]
    · apply le_of_mul_le_mul_left _ (add_pos hx hy)
      rw [combine_val u v hx hy]
      exact g.trans (add_le_add (mul_le_mul_of_nonneg_left gu hy.le) (mul_le_mul_of_nonneg_left gv hx.le))

theorem finite_reduction {z : Vec K} {x y : K → Vec V}
    (ha : ∀ i j, 0 ≤ A i j) (p : Pack A s t z x y) :
    ∃ u : Vec (Column A s t), Pack A s t u ca cb ∧
      ∑ c, u c = ∑ k, z k ∧ gain A z x y ≤ gain A u ca cb := by
  have H := fun k => decompose (reduce_column ha (p.legal k))
  let f := fun k => Classical.choose (H k)
  have e := fun k => Classical.choose_spec (H k)
  let u := fun c => ∑ k, z k * f k c
  have lin (g : Column A s t → ℝ) :
      val u g = ∑ k, z k * val (f k) g := by
    simp only [val,u,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have ea (i) : val u (fun c => ca c i) = ∑ k, z k * x k i := by
    rw [lin]
    exact sum_congr rfl fun k _ => congrArg (z k * ·) ((e k).2.2.1 i)
  have eb (i) : val u (fun c => cb c i) = ∑ k, z k * y k i := by
    rw [lin]
    exact sum_congr rfl fun k _ => congrArg (z k * ·) ((e k).2.2.2.1 i)
  refine ⟨u,⟨fun c => sum_nonneg fun k _ => mul_nonneg (p.pos k) ((e k).1 c),
    fun c => c.property.1,fun i => (ea i).le.trans (p.left i),
    fun i => (eb i).le.trans (p.right i)⟩,?_,?_⟩
  · have ev : val u (fun _ => 1) = ∑ k, z k := by
      rw [lin]
      apply sum_congr rfl
      intro k _
      rw [show val (f k) (fun _ => 1) = 1 from (e k).2.1,mul_one]
    simpa [val] using ev
  · change _ ≤ val u (fun c => B A (ca c) (cb c))
    rw [lin]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (e k).2.2.2.2 (p.pos k)
end

end Exchange
