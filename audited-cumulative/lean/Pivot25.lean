import Reserve24
noncomputable section
namespace AuditXXV
open Finset Classical Exchange AuditXXIV
set_option maxHeartbeats 3000000
variable {V : Type} [Fintype V] {K : V → V → ℝ}

theorem smallSurplus (b g : ℝ) (hb : 1/50≤b) (cap : b≤1/30)
    (p : 0≤g) (u : g≤1/150) (W x : Vec V) (box : Box W x)
    (mass : ∑ i,x i=1/2+g)
    (sym : ∀ i j,K i j=K j i) (tri : ∀ i j k,K i j≠0 → K i k≠0 → K j k=0)
    (rates : ∀ i j,0≤K i j ∧ K i j≤1)
    (opt : ∀ z,Half W z → b≤Q K z) :
    b*(1+2*g)/(1-2*g)≤Q K x := by
  rcases p.eq_or_lt with e|gp
  · subst g
    simpa using opt x ⟨box,by simpa using mass⟩
  by_contra! fail
  have bad := (lt_div_iff₀ (show 0<1-2*g by linarith)).mp fail
  let m : ℝ := 1/2+g
  let a := 2*Q K x/m
  have mp : 0<m := by unfold m;linarith
  have eq : a*m=2*Q K x := div_mul_cancel₀ _ mp.ne'
  have bn : 0<b := by linarith
  have qlo : b≤Q K x := by
    obtain ⟨z,hz,e⟩ := rescale K W x 0 box (fun i => ⟨le_rfl,(box i).1⟩)
      (by rw [sub_zero,mass];linarith)
    rw [sub_zero,mass] at e
    linarith [opt z hz,mul_le_mul_of_nonneg_right
      (show (1/2:ℝ)^2≤(1/2+g)^2 by linarith [sq_nonneg g])
      (bn.le.trans (opt z hz))]
  have ap : 3/40≤a := (le_div_iff₀ mp).mpr (by unfold m;linarith)
  have gain : Q K x-b<g*a := by
    apply lt_of_mul_lt_mul_right _ mp.le
    rw [mul_assoc,eq]
    unfold m;linarith
  have tiny : Q K x-b<1/1000 := by
    apply lt_of_mul_lt_mul_right _ (show 0≤1-2*g by linarith)
    linarith [mul_le_mul_of_nonneg_right cap p]
  let d := deg K x
  let S (i : V) := ∑ j,K i j*x j*d j
  have trial (i : V) (l : ℝ) (n : 0≤l) (h : l≤1) (c : l*d i≤g) :
      l*S i≤Q K x-b := by
    let y : Vec V := fun j => l*K i j*x j
    obtain ⟨by',_,my,cy⟩ := pivotRemoval x i l sym tri rates (fun j => (box j).1) n h
    have mh : 1/2≤∑ j,(x-y) j := by
      simp only [Pi.sub_apply,sum_sub_distrib,mass]
      change ∑ j,y j=l*d i at my
      linarith
    obtain ⟨z,hz,e⟩ := rescale K W x y box by' mh
    change Q K (x-y)=Q K x-l*S i at cy
    linarith [opt z hz,mul_le_mul_of_nonneg_right
      (mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) mh) (bn.le.trans (opt z hz))]
  have point (i : V) : S i<d i^2-a*d i+a^2 := by
    rcases le_total (d i) g with h|h
    · have dn : 0≤d i := sum_nonneg fun j _ => mul_nonneg (rates i j).1 (box j).1
      have k := trial i 1 zero_le_one le_rfl (by simpa using h)
      linarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/16)
        (show 1/16≤a-d i by linarith),mul_nonneg dn (show 0≤a by linarith)]
    have dp := gp.trans_le h
    have k := trial i (g/d i) (div_nonneg p dp.le) ((div_le_one dp).mpr h)
      (div_mul_cancel₀ _ dp.ne').le
    rw [div_mul_eq_mul_div] at k
    have j : S i<d i*a := by
      apply lt_of_mul_lt_mul_left _ p
      linarith [(div_le_iff₀ dp).mp k,mul_lt_mul_of_pos_right gain dp]
    linarith [sq_nonneg (d i-a)]
  obtain ⟨i,hi⟩ : ∃ i,0<x i := by
    by_contra! h
    linarith [sum_nonpos (s:=univ) (fun i _ => h i)]
  have h : ∑ j,x j*S j<∑ j,x j*(d j^2-a*d j+a^2) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (point j).le (box j).1)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (point i) hi⟩
  have id : ∑ j,x j*S j=∑ j,x j*d j^2 := secondMoment x sym
  have dd : ∑ j,x j*d j=2*Q K x := by unfold Q B dot d;ring
  rw [id] at h
  simp only [mul_add,mul_sub,mul_left_comm (x _) a,sum_add_distrib,sum_sub_distrib,
    ←mul_sum,←sum_mul,dd,mass] at h
  unfold m at eq
  linarith [congrArg (fun z => a*z) eq]

end AuditXXV
