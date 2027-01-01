import Copies
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

def price (G : Graph V) (s : V → ℝ) (l : ℝ) (i : V) := max (l-D G s i) 0
def gap (G : Graph V) (w s : V → ℝ) (l : ℝ) := 2*Q G s-l/2+av w (price G s l)

theorem linear (hw : PackingGap.Prob w) {l : ℝ} (hl : Low w (D G s) l) :
    ∃ v, Exchange.Half w v ∧ E G v s = l/2-av w (price G s l) := by
  let a := cut (fun i => D G s i < l) w
  let b := cut (fun i => D G s i ≤ l) w
  have wn : 0 ≤ w := fun i => hw.1 i
  have ab : a ≤ b := monoCut wn (fun _ h => le_of_lt h)
  have h : M a ≤ 1/2 := by
    have q := above wn hw.2 hl
    have z : cut (fun i => l ≤ D G s i) w = w-a := by
      funext i
      by_cases e : l ≤ D G s i
      · simp [a,cut,e,not_lt.mpr e]
      simp [a,cut,e,lt_of_not_ge e]
    rw [z,Msub,show M w = 1 from hw.2] at q
    linarith
  obtain ⟨u,un,ub,um⟩ := thin (sub_nonneg.mpr ab) (sub_nonneg.mpr h)
    (by rw [Msub]; exact sub_le_sub hl.1 le_rfl)
  let v := a+u
  have va : a ≤ v := le_add_of_nonneg_right un
  have vb : v ≤ b := by
    intro i
    have z := ub i
    simp only [Pi.sub_apply] at z
    change a i+u i ≤ b i
    linarith
  have vm : M v = 1/2 := by unfold v; rw [Madd,um]; ring
  have vn := (show 0 ≤ a from cut0 _ wn).trans va
  have vw := vb.trans (cutle _ wn)
  refine ⟨v,⟨fun i => ⟨vn i,vw i⟩,vm⟩,?_⟩
  have z (i : V) : v i*D G s i = v i*l-w i*price G s l i := by
    unfold price
    rcases lt_trichotomy (D G s i) l with e|e|e
    · have eq := va i
      simp only [a,cut,e,ite_true] at eq
      rw [le_antisymm (vw i) eq,max_eq_left (sub_nonneg.mpr e.le)]; ring
    · simp [e]
    have eq := vb i
    simp only [b,cut,not_le.mpr e,ite_false] at eq
    rw [le_antisymm eq (vn i),max_eq_right (sub_nonpos.mpr e.le)]; ring
  simp only [E,z,sum_sub_distrib,← sum_mul,show ∑ i,v i = 1/2 from vm,av]
  ring

theorem eighth (G : Graph V) (hs : Exchange.Half w s) : Q G s ≤ 1/8 := by
  have sn : 0 ≤ s := fun i => (hs.1 i).1
  have e := Ebound sn (fun i _ => Dle G sn i)
  rw [show M s = 1/2 from hs.2] at e
  unfold Q; linarith

theorem descent (hw : PackingGap.Prob w) (hs : Exchange.Half w s)
    {l : ℝ} (hl : Low w (D G s) l) (lo : ∀ v, Exchange.Half w v → β ≤ Q G v)
    (ht : 0 ≤ t) (ts : t ≤ 1) :
    t*gap G w s l ≤ Q G s-β+t^2/4 := by
  obtain ⟨v,hv,e⟩ := linear hw hl
  have ok : Exchange.Half w (s+t • (v-s)) := by
    constructor
    · intro i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      constructor
      · nlinarith [(hs.1 i).1,(hv.1 i).1]
      nlinarith [mul_le_mul_of_nonneg_left (hs.1 i).2 (sub_nonneg.mpr ts),
        mul_le_mul_of_nonneg_left (hv.1 i).2 ht]
    change M _ = _
    rw [Madd,Mscale,Msub,show M v = 1/2 from hv.2,show M s = 1/2 from hs.2]
    ring
  have y := lo _ ok
  rw [Qadd,Qscale,Esymm G s _,Escale,Esub,e] at y
  have b : Q G (v-s) ≤ 1/4 := by
    rw [Qsub]
    have sn : 0 ≤ s := fun i => (hs.1 i).1
    have nn : 0 ≤ E G v s := sum_nonneg fun i _ => mul_nonneg (hv.1 i).1 (D0 G sn i)
    linarith [eighth G hs,eighth G hv]
  unfold gap
  have z : E G s s = 2*Q G s := by unfold Q; ring
  rw [z] at y
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg t)]

end Pressure
