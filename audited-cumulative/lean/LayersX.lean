import MixX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

theorem cdf (S : Finset ℝ) (n : ∀ t ∈ S,0≤t) :
    ∃ a : ℝ → ℝ,(∀ t ∈ S,0≤a t) ∧
    (∀ x ∈ S,(∑ t ∈ S,if t≤x then a t else 0)=x) ∧
    (∀ r : ℝ,0≤r → (∀ x ∈ S,x≤r) → (∑ t ∈ S,a t)≤r) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  | insert b S h ih =>
    have ns := fun x (hx : x∈S) => n x (mem_insert_of_mem hx)
    obtain ⟨a,p,e,f⟩ := ih ns
    have bn : b∉S := fun g => (lt_irrefl b) (h b g)
    let u := fun t => if t=b then b-∑ x ∈ S,a x else a t
    have q (x) (hx : x∈S) : u x=a x := ite_eq_right (h x hx).ne
    have g : (∑ t ∈ insert b S,u t)=b := by
      rw [sum_insert bn,sum_congr (s₂:=S) rfl q]
      simp [u]
    refine ⟨u,?_,?_,fun r _ k => g.le.trans (k b (mem_insert_self _ _))⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp only [u,ite_true]
        exact sub_nonneg.mpr (f _ (n _ (mem_insert_self _ _)) fun i hi => (h i hi).le)
      rw [q x hx];exact p x hx
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · refine Eq.trans (sum_congr rfl ?_) g
      intro t ht
      exact ite_eq_left (by rcases mem_insert.mp ht with rfl|ht;exact le_rfl;exact (h t ht).le)
    rw [sum_insert bn,ite_eq_right (not_le.mpr (h x hx)),zero_add,←e x hx]
    exact sum_congr rfl fun i hi => by rw [q i hi,e x hx]

def pick (v : ℝ) (t : ℝ) (j : Bool) : ℝ :=
  if decide (0<v)=j ∧ t≤v^2 then 1 else 0

def joint (v w : ℝ) := if 0<v*w then min (v^2) (w^2) else 0

theorem layers (v : V → ℝ) (h : ∀ i,|v i|≤1) :
    ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (L : I → V → ℝ),
      (∀ i,0≤a i) ∧ (∑ i,a i)≤2 ∧ (∀ i j,L i j=0 ∨ L i j=1) ∧
      (∀ i, (∑ k,a k*L k i)=v i^2) ∧
      ∀ i j,(∑ k,a k*(L k i*L k j))=joint (v i) (v j) := by
  let S := univ.image fun i => v i^2
  have vs (i) : v i^2∈S := mem_image_of_mem _ (mem_univ i)
  obtain ⟨a,p,e,f⟩ := cdf S (by intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact sq_nonneg _)
  have u := f 1 (by norm_num) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
  have b (x : ℝ) (hx : x∈S) : (∑ t : S,if (t:ℝ)≤x then a t else 0)=x := by
    simpa using (Finset.sum_attach S (fun t => if t≤x then a t else 0)).trans (e x hx)
  refine ⟨Bool × ↥S,inferInstance,fun k => a k.2,fun k i => pick (v i) k.2 k.1,
    fun i => p _ i.2.2,?_,fun i j => by dsimp only [pick];split <;> simp,?_,?_⟩
  · have w : (∑ t : S,a t)≤1 := by simpa using (Finset.sum_attach S a).le.trans u
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    exact (add_le_add w w).trans (by norm_num)
  · intro i
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    by_cases g : 0<v i <;> simpa [pick,g] using b _ (vs i)
  intro i j
  have mn : min (v i^2) (v j^2)∈S := by rcases min_choice (v i^2) (v j^2) with g|g <;> rw [g] <;> apply vs
  have z : (∑ k : Bool × ↥S,a k.2*(pick (v i) k.2 k.1*pick (v j) k.2 k.1))=
      if decide (0<v i)=decide (0<v j) then min (v i^2) (v j^2) else 0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    by_cases g : 0<v i <;> by_cases k : 0<v j <;>
      simp [pick,g,k] <;> (rw [←b _ mn]; apply sum_congr rfl; intro t _; simp only [le_min_iff];split_ifs <;> simp_all)
  rw [z]
  unfold joint
  by_cases g : v i=0
  · simp [g,min_eq_left (sq_nonneg _)]
  by_cases k : v j=0
  · simp [k,min_eq_right (sq_nonneg _)]
  rcases lt_or_gt_of_ne g with a|a <;> rcases lt_or_gt_of_ne k with b|b <;>
    simp [a,b,not_lt_of_ge a.le,not_lt_of_ge b.le,mul_pos_iff]

end AuditXII
