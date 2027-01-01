import Masks
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

def deficit (ω : I → ℝ) (X : S → I → ℝ) (η : ℝ) (p : S → ℝ) :=
  ∑ i, ω i*max (η-joint p X i) 0

theorem balance (hp : Prob p) (ω : I → ℝ) (X : S → I → ℝ) (η β : ℝ) :
    av p (fun s => (∑ i, ω i*X s i)-β) + deficit ω X η p =
      positive ω X η p-(β-η*∑ i, ω i) := by
  rw [avSub,ac hp,swap]
  simp only [avMul,deficit,positive,joint,mul_sum]
  suffices ∑ i, (ω i*av p (fun s => X s i)+ω i*max (η-av p (fun s => X s i)) 0) =
      ∑ i, (ω i*max (av p (fun s => X s i)-η) 0+η*ω i) by
    rw [sum_add_distrib,sum_add_distrib] at this; linarith
  apply sum_congr rfl
  intro i _
  rcases le_total η (av p fun s => X s i) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring

theorem condition (hp : Prob p) (D : S → ℝ) (dn : ∀ s, 0 ≤ D s)
    (ht : 0 < t) (tu : t < 1) (small : av p D ≤ t^2) :
    ∃ q : S → ℝ, Prob q ∧ (∀ s, 0 < q s → D s ≤ t) ∧
      ∀ f : S → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 1) → av p f ≤ av q f+t := by
  let r s := if D s ≤ t then p s else 0
  have rn (s) : 0 ≤ r s := by unfold r; split; exact hp.1 s; exact le_rfl
  have rp (s) : r s ≤ p s := by unfold r; split; exact le_rfl; exact hp.1 s
  have le : M r ≤ 1 := (Mmono (show r ≤ p from rp)).trans hp.2.le
  have cut (s) : (p s-r s)*t ≤ p s*D s := by
    unfold r
    split
    · simpa using mul_nonneg (hp.1 s) (dn s)
    next e => simpa using mul_le_mul_of_nonneg_left (le_of_not_ge e) (hp.1 s)
  have z := (sum_le_sum (s:=univ) (fun s _ => cut s)).trans small
  rw [← sum_mul,sum_sub_distrib,hp.2,← show M r = ∑ i,r i from rfl] at z
  have m : 1-M r ≤ t := (mul_le_mul_iff_left₀ ht).mp (by linarith)
  have pos : 0 < M r := by linarith
  let q i := (M r)⁻¹*r i
  refine ⟨q,⟨fun s => mul_nonneg (inv_nonneg.mpr pos.le) (rn s),by
    unfold q; rw [← mul_sum]; exact inv_mul_cancel₀ pos.ne'⟩,?_,?_⟩
  · intro s h
    by_contra e
    simp [q,r,e] at h
  intro f hf
  have point (s) : p s*f s ≤ q s*f s+(p s-r s) := by
    have u : r s ≤ q s := (le_inv_mul_iff₀ pos).mpr (mul_le_of_le_one_left (rn s) le)
    nlinarith [mul_le_mul_of_nonneg_right u (hf s).1,
      mul_le_mul_of_nonneg_left (hf s).2 (sub_nonneg.mpr (rp s))]
  have a := sum_le_sum (s:=univ) (fun s _ => point s)
  rw [sum_add_distrib,sum_sub_distrib,hp.2] at a
  unfold av; unfold M at m; linarith

def keep (p : S → ℝ) (X : S → I → ℝ) (η : ℝ) (i : I) := η/2 ≤ joint p X i
def deleted (ω : I → ℝ) (P : I → Prop) := ∑ i, if P i then 0 else ω i

theorem common [Nonempty S] (ω : I → ℝ) (hn : ∀ i, 0 ≤ ω i)
    (X : S → I → ℝ) (box : ∀ s i, 0 ≤ X s i ∧ X s i ≤ 1)
    (he : 0 < η) (hu : η ≤ 1/4) (ht : 0 < t) (ts : t ≤ η/256)
    (lo : ∀ s, β ≤ ∑ i, ω i*X s i)
    (opt : ∀ k : I → ℝ, (∀ i, 0 ≤ k i ∧ k i ≤ 1) →
      ∃ s, score ω X η k s ≤ β-η*(∑ i, ω i)+t^2) :
    ∃ (P : I → Prop) (q : S → ℝ), Prob q ∧ (∀ i j, (∀ s, X s i = X s j) → (P i ↔ P j)) ∧ deleted ω P ≤ t/128 ∧
      (∀ s, 0 < q s → (∑ i, ω i*X s i) ≤ β+t) ∧
      (∀ i, P i → η/4 ≤ joint q X i) ∧
      (∑ i, if P i then ω i*max (η-joint q X i) 0 else 0) ≤ t^2+t*(∑ i, ω i) := by
  obtain ⟨k,p,v,hk,hp,lb,_,e,_,_⟩ := game ω hn X η
  obtain ⟨s,hs⟩ := opt k hk
  have d := balance hp ω X η β
  have a : 0 ≤ deficit ω X η p := sum_nonneg fun i _ => mul_nonneg (hn i) (le_max_right _ _)
  have b : 0 ≤ av p (fun j => (∑ i, ω i*X j i)-β) :=
    sum_nonneg fun j _ => mul_nonneg (hp.1 j) (sub_nonneg.mpr (lo j))
  obtain ⟨q,hq,r,u⟩ := condition hp _ (fun j => sub_nonneg.mpr (lo j)) ht
    (by linarith) (by linarith [lb s])
  have defb : deficit ω X η p ≤ t^2 := by linarith [lb s]
  refine ⟨keep p X η,q,hq,fun i j eq => by simp only [keep,joint,eq],?_,fun i h => by linarith [r i h],?_,?_⟩
  · have bound : deleted ω (keep p X η)*(η/2) ≤ deficit ω X η p := by
      unfold deleted deficit
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      split
      · rw [zero_mul]; exact mul_nonneg (hn i) (le_max_right _ _)
      next h =>
        unfold keep at h
        exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (η-joint p X i) 0]) (hn i)
    apply (mul_le_mul_iff_left₀ (show 0 < η/2 by positivity)).mp
    nlinarith
  · intro i h
    have m : joint p X i ≤ joint q X i+t := u _ (fun j => box j i)
    unfold keep at h
    linarith
  · apply le_trans _ (add_le_add_left defb (t*∑ i,ω i))
    unfold deficit
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have m : joint p X i ≤ joint q X i+t := u _ (fun j => box j i)
    have z := le_max_right (η-joint p X i) 0
    split
    · rw [mul_comm t,← mul_add]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [le_max_left (η-joint p X i) 0])
        (by linarith)) (hn i)
    exact add_nonneg (mul_nonneg (hn i) z) (mul_nonneg ht.le (hn i))

end Joint
