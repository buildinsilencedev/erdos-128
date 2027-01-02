import Fill23
import Product23
noncomputable section
namespace AuditXXIII
open Exchange Finset Classical
set_option maxHeartbeats 2000000
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]

theorem twoPartial (v y s : Vec V) (h : Box (v-y) s)
    (a : (free v y).card≤1) (b : (free (v-y) s).card≤1) :
    (free v (y+s)).card≤2 := by
  have sub : free v (y+s)⊆free v y ∪ free (v-y) s := by
    intro i hi
    obtain ⟨p,q⟩ := (mem_filter.mp hi).2
    simp only [Pi.add_apply] at p q
    rcases (h i).1.eq_or_lt with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by linarith,by linarith⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e,by rw [Pi.sub_apply];linarith⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a b))

theorem twoStage {A : V → V → ℝ} (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (v y : Vec V) (mass : ∑ i,v i=1) (hy : Half v y)
    (opt : ∀ t, Half v t → Q A y≤Q A t) (base : Q A y≤1/50)
    (corner : (free v y).card≤1) (w : ℝ) (p : 0≤w) (b : w≤1/2) :
    ∃ z, Box (v-y) z ∧ tot z=w ∧ (free (v-y) z).card≤1 ∧
      (free v (y+z)).card≤2 ∧ Q A (y+z)≤P w := by
  obtain ⟨r,yr,br,mr,qr⟩ := X1 sym diag bin tri v y mass hy opt base w p b
  have h : Box (v-y) (r-y) := fun i => ⟨sub_nonneg.mpr (yr i),by simp only [Pi.sub_apply];linarith [(br i).2]⟩
  obtain ⟨z,bz,mz,fz,qz⟩ := relative sym diag
    (fun i j => by rcases bin i j with d|d <;> linarith) y (v-y) (r-y) h
  rw [add_sub_cancel] at qz
  refine ⟨z,bz,?_,fz,twoPartial v y z bz corner fz,qz.trans qr⟩
  simp only [Pi.sub_apply,sum_sub_distrib,mr,hy.2] at mz
  unfold tot;linarith

theorem X4 (D r : V → ℝ) (i j : E → V) (k : E → ℝ) (c C w κ : ℝ)
    (nn : 0≤κ) (cap : κ*(C-c)=0) (cw : c*w=4/25*(C-c))
    (mass : ∑ a,D a=c) (quota : ∑ a,D a*r a=c*(1/2+w))
    (station : ∀ u : V → ℝ, ∑ a,u a*(r a-1/2+4/25+κ)=
      ∑ e,k e*(u (i e)*D (j e)+u (j e)*D (i e))) :
    ∃ θ : ℝ, 0<θ ∧ θ≤25/4 ∧ (c<C → θ=25/4) ∧
      (∀ u : V → ℝ, ∑ a,u a*(1+θ*(r a-1/2))=
        ∑ e,(u (i e)*(θ*k e*D (j e))+u (j e)*(θ*k e*D (i e)))) ∧
      2*∑ e,θ*k e*D (i e)*D (j e)=C := by
  let θ : ℝ := 1/(4/25+κ)
  obtain ⟨pos,bound,eq⟩ := normalization κ nn
  change θ*(4/25+κ)=1 at eq
  have id (u : V → ℝ) : ∑ a,u a*(1+θ*(r a-1/2))=
      ∑ e,(u (i e)*(θ*k e*D (j e))+u (j e)*(θ*k e*D (i e))) := by
    calc
      _ = θ*∑ a,u a*(r a-1/2+4/25+κ) := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by linarith [congrArg (fun z => u a*z) eq]
      _ = _ := by rw [station,mul_sum];exact sum_congr rfl fun _ _ => by ring
  refine ⟨θ,pos,bound,?_,id,?_⟩
  · intro lt
    have z := (mul_eq_zero.mp cap).resolve_right (sub_pos.mpr lt).ne'
    norm_num [θ,z]
  have norm : θ*(c*w)=C-c := by
    linarith [congrArg (fun z => θ*z) cw,congrArg (fun z => θ*z) cap,
      congrArg (fun z => (C-c)*z) eq]
  rw [mul_sum]
  refine Eq.trans (b:=∑ a,D a*(1+θ*(r a-1/2))) ?_ ?_
  · rw [id];exact sum_congr rfl fun _ _ => by ring
  have split (a : V) : D a*(1+θ*(r a-1/2))=D a+θ*(D a*r a)-θ/2*D a := by ring
  simp only [split,sum_sub_distrib,sum_add_distrib,←mul_sum,mass,quota]
  linarith

theorem X17reverse (W S : V → ℝ) (r : J → V → ℝ) (θ : J → ℝ)
    (w : ∀ i,0≤W i) (mass : ∑ i,W i<1) (n : ∀ j,0≤θ j)
    (rows : ∀ j,∑ i,W i*r j i≤(∑ i,W i)/2)
    (bud : ∀ i,S i≤1+∑ j,θ j*(r j i-1/2))
    (i j : E → V) (x y h : E → ℝ) (nx : ∀ e,0≤x e) (ny : ∀ e,0≤y e)
    (inc : ∑ a,W a*S a=∑ e,(W (i e)*x e+W (j e)*y e))
    (root : ∀ e,h e^2=W (i e)*W (j e)*x e*y e)
    (objective : 1≤2*∑ e,h e) : False := by
  refine obstruction W S r θ w mass n rows bud (objective.trans ?_)
  rw [inc,mul_sum]
  exact sum_le_sum fun e _ => edgeAM _ _ _ (mul_nonneg (w _) (nx e))
    (mul_nonneg (w _) (ny e)) (by rw [root];ring)

theorem correctionPrice (v u z d l : ℝ) (a : 0≤u) (b : u≤v)
    (p : 0<z → d≤l) (q : z<1 → l≤d) :
    0≤(d-l)*(u-v*z) := by
  rcases lt_trichotomy d l with h|h|h
  · have e := le_of_not_gt (fun e => h.not_ge (q e))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
      (sub_nonpos.mpr (b.trans (le_mul_of_one_le_right (a.trans b) e)))
  · simp [h]
  have e := le_of_not_gt (fun e => h.not_ge (p e))
  exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (a.trans b) e).trans a))

theorem D4 {K H : V → V → ℝ} (k : ∀ i j,K i j=K j i) (h : ∀ i j,H i j=H j i)
    (y t g : Vec V) (ind : Ind K t) (missing lost Pm : ℝ)
    (pay : Q K y-Q H y=missing-lost) :
    Q K (y+t)-Q H (y+g)-Pm=missing+(B K t y-B H g y-Pm)-(lost+Q H g) := by
  rw [addQ k _ _ ind,mixedQ h];linarith

end AuditXXIII
