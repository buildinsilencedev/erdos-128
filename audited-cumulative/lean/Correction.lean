import Inverse
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def rowOK (r L M a K : ℝ) :=
  0 < a ∧ 0 < K ∧ K ≤ 12 ∧
  K*(L+r-c)=2+a ∧ 1-r+3*(r-c)+M=(2+a)*(L+r-c) ∧
  9/1000 ≤ c*(1+(r-c))-M^2/(4*a)

theorem coefficients (r L M : ℝ)
    (table : (c ≤ r ∧ r ≤ 8/25 ∧ L=2/5 ∧ M=1) ∨
      (8/25 ≤ r ∧ r ≤ 21/50 ∧ L=23/50 ∧ M=4/5) ∨
      (21/50 ≤ r ∧ r ≤ 1/2 ∧ L=1/2 ∧ M=7/10)) :
    ∃ a K,rowOK r L M a K := by
  let k := 1+M-c-2*L
  let d := L+r-c
  have p : 0<d ∧ 0<k ∧ 2*d+k ≤ 12*d^2 ∧
      (9/1000)*4*k+M^2*d ≤ c*(1+(r-c))*4*k := by
    unfold d k
    unfold c at *
    rcases table with ⟨u,v,rfl,rfl⟩|⟨u,v,rfl,rfl⟩|⟨u,v,rfl,rfl⟩ <;>
      refine ⟨by linarith,by linarith,?_,by linarith⟩ <;> nlinarith
  obtain ⟨dp,kp,b1,b2⟩ := p
  refine ⟨k/d,(2+k/d)/d,div_pos kp dp,by positivity,?_,div_mul_cancel₀ _ dp.ne',?_,?_⟩
  · field_simp
    linarith
  · change _ = (2+k/d)*d
    rw [add_mul,div_mul_cancel₀ _ dp.ne']
    unfold d k
    ring
  field_simp
  linarith

theorem edgeExpansion (r V U D2 D3 C3 H4 vw dw ww : ℝ)
    (e1 : C3-r*D2=r*V+vw-(r-c)*V)
    (e2 : D3-C3=U-vw+(r-c)*V) :
    H4+2*(dw-(r-c)*U-ww+2*(r-c)*vw-(r-c)^2*V+r*(D3-C3))-
      r*(D3-C3)-(r-c)*(D2-D3+C3)-(H4-C3+c*D2) =
    c*(1+(r-c))*V+c*U+(1-r+3*(r-c))*vw+2*dw-2*ww := by
  linarith only [e1,congrArg (fun x => (2*r-c)*x) e2]

theorem young (π v w d : V → ℝ) (M a : ℝ) (ap : 0<a)
    (n : ∀ i,0 ≤ π i) (box : ∀ i,0 ≤ d i ∧ d i ≤ M) :
    M*(∑ i,π i*(v i*w i))-a*(∑ i,π i*w i^2)-M^2/(4*a)*(∑ i,π i*v i^2) ≤
      2*(∑ i,π i*(d i*v i*w i)) := by
  have t (i) : M*(v i*w i)-a*w i^2-M^2/(4*a)*v i^2 ≤ 2*(d i*v i*w i) := by
    have z := mul_nonneg (mul_nonneg (box i).1 (sub_nonneg.mpr (box i).2)) (sq_nonneg (v i))
    field_simp
    linarith only [z,sq_nonneg (2*a*w i+(2*d i-M)*v i)]
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (t i) (n i)]

theorem correction (r L M a K V U vw dw ww edge P Ny : ℝ) (h : rowOK r L M a K)
    (vn : 0 ≤ V)
    (e : edge-P=c*(1+(r-c))*V+c*U+(1-r+3*(r-c))*vw+2*dw-2*ww)
    (y : M*vw-a*ww-M^2/(4*a)*V ≤ 2*dw)
    (psd : -Ny ≤ (L+r-c)*((L+r-c)*vw-ww)) :
    P+c*U+9/1000*V ≤ edge+K*Ny := by
  obtain ⟨_,p,_,h1,h2,h3⟩ := h
  linarith only [e,y,mul_le_mul_of_nonneg_left psd p.le,mul_le_mul_of_nonneg_right h3 vn,
    congrArg (fun t => t*((L+r-c)*vw-ww)) h1,congrArg (fun t => t*vw) h2]

theorem clebsch (a q : ℝ) (h : 1/5 ≤ a) (u : a ≤ 1)
    (s : -3*(6+10*(1-a)^2) ≤ q) (t : -6-48*(1-a)-26*(1-a)^2 ≤ q) :
    261/50 ≤ (80+q-26*a^2)/8 := by
  rcases le_total a (4/5) with e|e
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr u)]

end CenterXI
