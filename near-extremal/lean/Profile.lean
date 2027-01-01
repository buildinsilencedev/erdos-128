import Coins
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

def test (G : Graph V) (β t : ℝ) (s : V → ℝ) (l : ℝ) (f : V → ℝ) :=
  l/2-2*β-max (l-∑ i, s i*f i) 0 + (1-t)/t*(Q G s-β)
theorem flip {I : Type} [Fintype I] (p : J → ℝ) (q : I → ℝ) (F : J → I → ℝ) :
    av p (fun j => av q (F j)) = av q (fun i => av p (fun j => F j i)) := by
  simp only [av,mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem extend (ht : 0 < t) (p : J → ℝ) (x : J → V → ℝ) (l : J → ℝ)
    (hp : PackingGap.Prob p) (small : ∀ j, ∑ i, (x j i)^2 ≤ t^2/9)
    (a : ∀ I : V → Prop, av p (fun j => payoff G β t (x j) (l j) I) ≤
        14*t/3+Q G (cut I w)/t^3) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    av p (fun j => test G β t (x j) (l j) f) ≤ 5*t+Q G (w*f)/t^3 := by
  let d := dice f
  have dp : PackingGap.Prob d := (coins hf).1
  let F (j : J) (b : V → Bool) := payoff G β t (x j) (l j) (fun i => b i=true)
  have step (j : J) : test G β t (x j) (l j) f ≤ av d (F j) + t/3 := by
    let y := ∑ i, x j i*f i
    let z (b : V → Bool) := ∑ i, x j i*bit (b i)
    have q (b : V → Bool) : 2*t*(test G β t (x j) (l j) f - F j b) ≤
        3*(z b-y)^2+t^2/3 := by
      have eq : M (cut (fun i => b i=true) (x j)) = z b := by
        apply sum_congr rfl
        intro i _
        by_cases h : b i=true <;> simp [cut,bit,h]
      unfold F test payoff
      rw [eq]
      have hv := le_max_left (l j-y) 0
      have hn := le_max_right (l j-y) 0
      change 2*t*(_ - _) ≤ _
      rcases le_total (l j-z b) 0 with e|e
      · rw [max_eq_right e]
        unfold y at *
        nlinarith only [mul_nonneg ht.le hn,sq_nonneg (z b-∑ i, x j i*f i),sq_nonneg t]
      rw [max_eq_left e]
      have m := sq_nonneg (3*(z b-y)+t)
      unfold y at *
      nlinarith only [mul_le_mul_of_nonneg_left hv ht.le,m]
    have u := avg_le dp q
    have v : av d (fun b => (z b-y)^2) ≤ t^2/9 := (spread hf (x j)).trans (small j)
    have scal (c : ℝ) (g : (V → Bool) → ℝ) : av d (fun b => c*g b) = c*av d g := by
      simp only [av,mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [scal] at u
    have add (g : (V → Bool) → ℝ) (c : ℝ) : av d (fun b => g b+c) = av d g+c := by
      simp [av,mul_add,sum_add_distrib,← sum_mul,dp.2]
    rw [add,scal] at u
    have sub (c : ℝ) : av d (fun b => c-F j b) = c-av d (F j) := by
      simp [av,mul_sub,sum_sub_distrib,← sum_mul,dp.2]
    rw [sub] at u
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith
  apply (avg_le hp step).trans
  have b := avg_le dp (fun b => a (fun i => b i=true))
  have c : av d (fun b => 14*t/3+Q G (cut (fun i => b i=true) w)/t^3) =
      14*t/3 + Q G (w*f)/t^3 := by
    rw [← coinCost hf]
    simp only [av,d,mul_add,sum_add_distrib,← sum_mul, (coins hf).1.2,one_mul,
      mul_div_assoc',← sum_div]
  rw [c] at b
  have e : av p (fun j => av d (F j)+t/3) = av p (fun j => av d (F j))+t/3 := by
    simp [av,mul_add,sum_add_distrib,← sum_mul,hp.2]
  rw [e,flip]
  exact (add_le_add_left b _).trans (by linarith)

end Pressure
