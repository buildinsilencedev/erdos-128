import Joint23
noncomputable section
namespace AuditXXIV
open Finset Classical Exchange
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {K : V → V → ℝ}

theorem pivotRemoval (x : Vec V) (i : V) (l : ℝ)
    (sym : ∀ u v,K u v=K v u) (tri : ∀ i j k,K i j≠0 → K i k≠0 → K j k=0)
    (rates : ∀ i j,0≤K i j ∧ K i j≤1) (xn : ∀ j,0≤x j)
    (lp : 0≤l) (lu : l≤1) :
    let y : Vec V := fun j => l*K i j*x j
    Box x y ∧ Ind K y ∧ ∑ j,y j=l*deg K x i ∧
    Q K (x-y)=Q K x-l*(∑ j,K i j*x j*deg K x j) := by
  intro y
  have h : Ind K y := by
    intro j k a b
    exact tri i j k (right_ne_zero_of_mul (left_ne_zero_of_mul a))
      (right_ne_zero_of_mul (left_ne_zero_of_mul b))
  refine ⟨fun j => ⟨mul_nonneg (mul_nonneg lp (rates i j).1) (xn j),
    mul_le_of_le_one_left (xn j) ((mul_le_of_le_one_left (rates i j).1 lu).trans (rates i j).2)⟩,
    h,by simp [y,deg,mul_sum,mul_assoc],?_⟩
  have z : Ind K (0 : Vec V) := by simp [Ind]
  have t := raw sym h z x
  have e (a : Vec V) : B K 0 a=0 := by simp [B,dot]
  have b : B K y x=l*(∑ j,K i j*x j*deg K x j) := by simp [B,dot,y,mul_sum,mul_assoc]
  rw [add_zero,e,Exchange.symm sym y 0,e,b] at t
  linarith

theorem rescale (K : V → V → ℝ) (w x y : Vec V) (box : Box w x) (sub : Box x y)
    (q : 1/2≤∑ j,(x-y) j) :
    ∃ z, Half w z ∧ (∑ j,(x-y) j)^2*Q K z=Q K (x-y)/4 := by
  let m := ∑ j,(x-y) j
  have p : 0<m := by unfold m;linarith
  let c := (1/2)/m
  have cp : 0≤c := by unfold c;positivity
  have cu : c≤1 := (div_le_one p).mpr q
  let z : Vec V := fun j => c*(x-y) j
  have n (j : V) : 0≤(x-y) j := sub_nonneg.mpr (sub j).2
  refine ⟨z,⟨fun j => ⟨mul_nonneg cp (n j), (mul_le_of_le_one_left (n j) cu).trans
    ((sub_le_self _ (sub j).1).trans (box j).2)⟩,?_⟩,?_⟩
  · unfold z
    rw [←mul_sum]
    exact div_mul_cancel₀ _ p.ne'
  have dz (i : V) : deg K z i=c*deg K (x-y) i := by
    simp only [deg,z,mul_left_comm (K i _) c,mul_sum]
  have e : Q K z=c^2*Q K (x-y) := by
    unfold Q B dot
    simp only [dz,z]
    rw [←mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [e,←mul_assoc,←mul_pow,show (∑ j,(x-y) j)*c=1/2 from mul_div_cancel₀ _ p.ne']
  ring

theorem Z4 (q b l m d s x : ℝ) (h : (m-l*d)^2*x=(q-l*s)/4) :
    q-4*b*m^2=l*(s-8*b*m*d+4*b*l*d^2)+4*(m-l*d)^2*(x-b) := by linarith

theorem Z5 (q A m g U v loss H r E : ℝ) (p : 0<m)
    (eq : H=2*q/g+U-4*q/m)
    (star : H*r=2*q*A*g+U*r)
    (summed : (2*q/g+U)*(q-A*m^2)=4*q^2/m+v-4*A*m*q+A*(2*q*g-loss)+E) :
    H*(q-A*m^2-r)=v-(U*r+A*loss)+E := by
  have h : 4*q/m*(q-A*m^2)=4*q^2/m-4*A*m*q := by field_simp
  linarith [congrArg (fun z => z*(q-A*m^2)) eq]

theorem lowClip (A g d r : ℝ) (an : 0≤A) (p : 0<g) (dn : 0≤d)
    (bound : A*g^2≤r) : (1-d/g)*(r+A*g*d)≤r := by
  field_simp
  linarith [mul_le_mul_of_nonneg_left bound dn,mul_nonneg (mul_nonneg an p.le) (sq_nonneg d)]

theorem variancePay (r avg g d : ℝ) (low : d≤g) (gap : 8/100-28/100*g≤avg-g)
    (u : g≤9/100) (star : r≤(2/15)*(9/100)^2/(1-36/100)) :
    r≤3/5*(d-avg)^2 := by
  have l : 137/2500≤avg-d := by linarith
  linarith [mul_self_le_mul_self (by norm_num) l]

theorem Z6 (x d v e H : ℝ) (p : 0<H) (n : 0≤e)
    (l : d≤3/5*v) (h : H*x=v-d+e) : 2*v/(5*H)≤x := by
  exact (div_le_iff₀ (by positivity : 0<5*H)).mpr (by linarith)

theorem Z7 (q b g s r d gain missing : ℝ) (res : s=b-(q-missing))
    (pay : q-4*b*(1/2+g)^2-r=d+gain) :
    missing=4*b*g+s+4*b*g^2+r+d+gain := by linarith

theorem Z8 (b B x u gain α : ℝ) (n : 0≤α) (opt : b≤x)
    (legal : b+B≤x+u-gain) :
    α*max 0 (gain-(u-B))≤α*(x-b) ∧
      (gain=x+u-b-B → α*max 0 (gain-(u-B))=α*(x-b)) := by
  constructor
  · exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) n
  intro e
  rw [max_eq_right (by linarith : 0≤gain-(u-B))]
  congr 1;linarith

theorem coupling {T : Type} [Fintype T] (π : T → V → ℝ) (μ cost : V → ℝ) (f : T → V → ℝ)
    (nn : ∀ i j,0≤π i j) (marg : ∀ j,∑ i,π i j=μ j)
    (pay : ∀ i j,f i j≤cost j) :
    ∑ i,∑ j,π i j*f i j≤∑ j,μ j*cost j := by
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [←marg,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pay i j) (nn i j)

theorem Z10 (p x y u v : ℝ) (n : 0≤p) (h : p≤1) (opp : (x-u)*(y-v)≤0) :
    p*x*y+(1-p)*u*v≤(p*x+(1-p)*u)*(p*y+(1-p)*v) := by
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg n (sub_nonneg.mpr h)) opp]

theorem secondMoment (x : Vec V) (sym : ∀ i j,K i j=K j i) :
    ∑ i,x i*(∑ j,K i j*x j*deg K x j)=∑ i,x i*(deg K x i)^2 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv => rhs;rw [sq,←mul_assoc];lhs;rhs;unfold deg
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by rw [sym j i];ring

theorem centered (x d : Vec V) (p : ℝ) :
    ∑ i,x i*(d i-p)^2=(∑ i,x i*d i^2)-2*p*(∑ i,x i*d i)+p^2*(∑ i,x i) := by
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem clipRule (d g : ℝ) (p : 0<g) :
    ∃ l : ℝ,0<l ∧ l≤1 ∧ l*d=min d g ∧ 1/l=d/g+max 0 (1-d/g) := by
  rcases le_total d g with h|h
  · refine ⟨1,one_pos,le_rfl,by simp [min_eq_left h],?_⟩
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one p).mpr h))]
    ring
  have t := p.trans_le h
  refine ⟨g/d,by positivity,(div_le_one t).mpr h,by rw [min_eq_right h,div_mul_cancel₀ _ t.ne'],?_⟩
  rw [max_eq_left (sub_nonpos.mpr ((le_div_iff₀ p).mpr (by linarith)))]
  field_simp
  ring

end AuditXXIV
