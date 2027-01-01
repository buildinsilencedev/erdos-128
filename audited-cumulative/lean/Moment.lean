import PrefixSum
noncomputable section
namespace MomentX
open Finset Classical
variable {V : Type} [Fintype V]

variable {X : Type}

def moment (w : V → ℝ) (step : X → V → X) (F : X → ℝ) (x : X) (R : ℕ) :=
  total (fun _ => w) step (fun y => F y^(R^3)) (R^2) x / (R : ℝ)^2

theorem sandwich (w : V → ℝ) (step : X → V → X) (F P : X → ℝ) (x : X)
    (q : X → V → ℝ) (R : ℕ) (r : 2 ≤ R) (h : ℝ)
    (hw : Law w) (hq : ∀ y,Law (q y)) (d : ∀ y i,q y i ≤ 2*w i)
    (f : ∀ y,0 ≤ F y ∧ F y ≤ h) (pn : ∀ y,0 ≤ P y) (pi : P x ≤ R/2)
    (drift : ∀ y,h-1/(2*R : ℝ)+∑ i,q y i*P (step y i) ≤ F y+P y) :
    (max 0 (h-1/(R : ℝ)))^(R^3)/2^(R^2-1) ≤ moment w step F x R ∧
      moment w step F x R ≤ h^(R^3) := by
  let G := fun y => F y^(R^3)
  let a := h-1/(R : ℝ)
  have rp : 0 < R := by omega
  have pos : (0 : ℝ) < R := by exact_mod_cast rp
  have nn : 0 < R^2 := by positivity
  have k : R^2-1+1=R^2 := by omega
  have l : 0 < R^3 := by positivity
  have dd := dominate q (fun _ => w) step G hq d (fun y => pow_nonneg (f y).1 _) (R^2-1) x
  rw [k] at dd
  have lo : (R : ℝ)^2*(max 0 a)^(R^3) ≤ total q step G (R^2) x := by
    rcases le_total a 0 with b|b
    · rw [max_eq_left b,zero_pow l.ne',mul_zero]; exact dd.1
    rw [max_eq_right b]
    let n := R^3-1
    have eq : R^3=n+1 := by unfold n; omega
    let C := (n+1 : ℝ)*a^n
    have cp : 0 ≤ C := by unfold C; positivity
    let B := a^(R^3)+C*(h-1/(2*R : ℝ)-a)
    have z (y) : B+∑ i,q y i*(C*P (step y i)) ≤ G y+C*P y := by
      have e : (∑ i,q y i*(C*P (step y i)))=C*∑ i,q y i*P (step y i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [e]
      have t : a^(R^3)+C*(F y-a) ≤ G y := by
        unfold G
        rw [eq]
        exact tangent _ _ (f y).1 b n
      unfold B
      linarith only [t,mul_le_mul_of_nonneg_left (drift y) cp]
    have u := telescope q step G (fun y => C*P y) hq (fun y => mul_nonneg cp (pn y)) B z (R^2) x
    rw [Nat.cast_pow] at u
    have m : (R : ℝ)^2*(h-1/(2*R : ℝ)-a)=R/2 := by
      unfold a
      field_simp
      ring
    unfold B at u
    linarith only [u,mul_le_mul_of_nonneg_left pi cp,congrArg (fun v : ℝ => C*v) m]
  unfold moment
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change (max 0 a)^(R^3)*(R : ℝ)^2 ≤ total (fun _ => w) step G (R^2) x * _
    rw [mul_comm,mul_comm _ (2 ^ _)]
    exact lo.trans dd.2
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm,←Nat.cast_pow]
  exact upper (fun _ => w) step G (fun _ => hw) _ (fun y => pow_le_pow_left₀ (f y).1 (f y).2 _) _ _

end MomentX
