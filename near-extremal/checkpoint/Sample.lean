import Tuple
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

variable {S I : Type} [Fintype S] [Nonempty S] [Fintype I]
def av (p f : I → ℝ) := ∑ i, p i*f i
variable {p : I → ℝ}
theorem avg_le {f g : I → ℝ} (hp : PackingGap.Prob p) (h : ∀ i, f i ≤ g i) :
    av p f ≤ av p g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
theorem ac (hp : PackingGap.Prob p) (a : ℝ) : av p (fun _ => a) = a := by
  rw [av,← sum_mul,hp.2,one_mul]
def top (c : S → ℝ) := univ.sup' univ_nonempty c
theorem upper (c : S → ℝ) (s : S) : c s ≤ top c := le_sup' c (mem_univ s)
def noise (p : I → ℝ) (L : S → I → ℝ) (q : I → ℝ) (i : I) (s : S) :=
  max (L s i) 0 - av p (fun j => max (L s j) 0) + (q i - av p q)
def U (p : I → ℝ) (L : S → I → ℝ) (q : I → ℝ) : ℕ → (S → ℝ) → ℝ
  | 0,c => top c
  | n+1,c => av p (fun i => U p L q n (fun s => c s + noise p L q i s))
theorem oneStep (hp : PackingGap.Prob p) (L : S → I → ℝ) (q : I → ℝ) (n : ℕ) (c : S → ℝ) :
    U p L q (n+1) c ≤ av p (fun i =>
      (U p L q n (fun s => c s + 2*L s i) + U p L q n (fun s => c s - 2*L s i))/2) := by
  induction n generalizing c with
  | zero =>
    simp only [U]
    let f i s := c s + noise p L q i s
    have h (i : I) : ∃ s, top (f i) = f i s := by
      obtain ⟨s,_,e⟩ := exists_max_image univ (f i) univ_nonempty
      exact ⟨s,le_antisymm (sup'_le _ _ (fun j hj => e j hj)) (upper _ _)⟩
    choose a ha using h
    let m (i : I) := top (fun s => c s+2*L s i)+top (fun s => c s-2*L s i)
    let g i j := c (a i)+max (L (a i) i) 0-max (L (a i) j) 0+q i-q j
    have pair (i j : I) : g i j + g j i ≤ m i/2 + m j/2 := by
      have b (k : I) (u v : S) :
          c u + c v + 2*(max (L u k) 0-max (L v k) 0) ≤ m k := by
        have h1 := upper (fun s => c s+2*L s k) u
        have h2 := upper (fun s => c s-2*L s k) v
        have h3 := upper (fun s => c s+2*L s k) v
        have h4 := upper (fun s => c s-2*L s k) u
        unfold m
        rcases le_total (L u k) 0 with e|e
        · rw [max_eq_right e]; linarith [le_max_right (L v k) 0]
        rw [max_eq_left e]; linarith [le_max_left (L v k) 0]
      unfold g
      linarith only [b i (a i) (a j),b j (a j) (a i)]
    have e (i : I) : top (f i) = av p (g i) := by
      rw [ha]
      simp only [f,noise,g,av,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,← sum_mul,hp.2]
      ring
    have y := avg_le hp (fun i => avg_le hp (pair i))
    change av p (fun i => top (f i)) ≤ av p (fun i => m i/2)
    simp_rw [e]
    have swap : av p (fun i => av p (fun j => g j i)) = av p (fun i => av p (g i)) := by
      simp only [av,mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    have add (u v : I → ℝ) : av p (fun i => u i+v i) = av p u + av p v := by
      simp [av,mul_add,sum_add_distrib]
    simp only [add,ac hp] at y
    linarith
  | succ n ih =>
    rw [U]
    apply le_trans (avg_le hp (fun j => ih (fun s => c s + noise p L q j s)))
    have half (u v : I → ℝ) : (av p u+av p v)/2 = av p (fun j => (u j+v j)/2) := by
      simp [av,mul_div_assoc',mul_add,← sum_div,sum_add_distrib]
    simp only [U,half,sub_eq_add_neg,add_right_comm (c _) (noise _ _ _ _ _)]
    simp only [av,mul_sum]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _)

theorem realize (hp : PackingGap.Prob p) (L : S → I → ℝ) (q : I → ℝ) (n : ℕ) (c : S → ℝ) :
    ∃ a : Fin n → I, ∀ s, c s + ∑ j, noise p L q (a j) s ≤ U p L q n c := by
  induction n generalizing c with
  | zero => exact ⟨Fin.elim0,fun s => by simpa [U] using upper c s⟩
  | succ n ih =>
    let f i := U p L q n (fun s => c s + noise p L q i s)
    obtain ⟨i,hi⟩ : ∃ i, f i ≤ av p f := by
      by_contra! h
      obtain ⟨i,hi⟩ := AstraA.nonempty (x:=p) (by rw [show M p = 1 from hp.2]; norm_num)
      have z : av p (fun _ => av p f) < av p f :=
        sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hp.1 j))
          ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
      rw [ac hp] at z
      exact lt_irrefl _ z
    obtain ⟨a,b⟩ := ih (fun s => c s+noise p L q i s)
    refine ⟨Fin.cons i a,fun s => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← add_assoc]
    exact (b s).trans hi

theorem sample (hp : PackingGap.Prob p) (L : S → I → ℝ) (q : I → ℝ)
    (w : V → ℝ) (hw : PackingGap.Prob w) (x : S → V → ℝ) (l : S → ℝ)
    (f : I → V → ℝ) (defL : ∀ s i, L s i = l s + ∑ j, x s j * f i j)
    (hx : ∀ s, Exchange.Half w (x s)) (hl : ∀ s, (l s)^2 ≤ 1/16)
    (hf : ∀ i j, (f i j)^2 ≤ 1/4) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k*t^2) :
    ∃ a : Fin k → I, ∀ s, ∑ j, noise p L q (a j) s ≤ k*(2*t) := by
  let F (b : ℝ) (v : V → ℝ) (s : S) := 2*(b*l s+∑ j, x s j*v j)
  let R (b : ℝ) (v : V → ℝ) := t*(b^2 + ∑ j, w j*(v j)^2)
  have h (n : ℕ) (b : ℝ) (v : V → ℝ) :
      U p L q n (F b v) ≤ R b v + 9/16/t + n*(5*t/4) := by
    induction n generalizing b v with
    | zero =>
      rw [U]
      apply sup'_le
      intro s _
      have m := sum_le_sum (s:=univ) (fun j _ =>
        show 2*t*(x s j*v j) ≤ t^2*(w j*(v j)^2)+x s j by
          nlinarith only [mul_nonneg (hx s |>.1 j).1 (sq_nonneg (t*v j-1)),
            mul_nonneg (sub_nonneg.mpr (hx s |>.1 j).2) (sq_nonneg (t*v j))])
      rw [sum_add_distrib,← mul_sum,← mul_sum,(hx s).2] at m
      unfold F R
      field_simp
      nlinarith only [m,hl s,sq_nonneg (t*b-l s)]
    | succ n ih =>
      apply (oneStep hp L q n (F b v)).trans
      nth_rw 1 [← ac hp (R b v + 9/16/t + (↑(n+1:ℕ):ℝ)*(5*t/4))]
      apply avg_le hp
      intro i
      have a : (fun s => F b v s + 2*L s i) = F (b+1) (v+f i) := by
        funext s; simp only [F,defL,Pi.add_apply,mul_add,sum_add_distrib]; ring
      have d : (fun s => F b v s - 2*L s i) = F (b-1) (v-f i) := by
        funext s; simp only [F,defL,Pi.sub_apply,mul_sub,sum_sub_distrib]; ring
      rw [a,d]
      have m := sum_le_sum (s:=univ) (fun j _ =>
        show w j*((v+f i) j)^2+w j*((v-f i) j)^2 ≤ 2*(w j*(v j)^2)+w j/2 by
          simp only [Pi.add_apply,Pi.sub_apply]
          nlinarith only [mul_le_mul_of_nonneg_left (hf i j) (hw.1 j)])
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_div,hw.2] at m
      apply le_trans (div_le_div_of_nonneg_right (add_le_add (ih (b+1) (v+f i))
        (ih (b-1) (v-f i))) (by norm_num : (0:ℝ) ≤ 2))
      unfold R
      push_cast
      linarith only [mul_le_mul_of_nonneg_left m ht.le]
  obtain ⟨a,b⟩ := realize hp L q k (F 0 0)
  refine ⟨a,fun s => ?_⟩
  have z := (b s).trans (h k 0 0)
  simp [F,R] at z
  apply z.trans
  field_simp
  nlinarith

end Pressure
