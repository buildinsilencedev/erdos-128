import Reduction
noncomputable section
namespace Slots
open Finset Classical
variable {I C : Type*} [Fintype I] [Fintype C]
theorem uniform_pos (p : C → Prop) (f : C → ℝ) (h : ∀ c, p c → 0 < f c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c, p c → ε ≤ f c := by
  by_cases e : (univ.filter p).Nonempty
  · obtain ⟨c,hc,le⟩ := exists_min_image _ f e
    exact ⟨f c,h c (mem_filter.mp hc).2,fun i hi => le i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  exact ⟨1,one_pos,fun i hi => (e ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩

theorem alternative [Nonempty C] (R : C → I → ℝ) (w : I → ℝ) (g : C → ℝ) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ c i, 0 ≤ R c i)
    (fail : ¬ ∃ z : C → ℝ, (∀ c, 0 ≤ z c) ∧
      (∀ i, (∑ c, z c * R c i) ≤ w i) ∧ t ≤ ∑ c, z c * g c) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ c, g c ≤ ∑ i, u i * R c i) ∧ ∑ i, u i*w i < t := by
  have ht : 0 < t := by
    by_contra! e
    exact fail ⟨fun _ => 0,fun _ => le_rfl,fun i => by simpa using hw i,by simpa using e⟩
  let a (c : C) := if 0 < g c then t/g c else 0
  let A (c : C) : Option I → ℝ
    | none => t - a c * g c
    | some i => a c * R c i - w i
  have h : ¬ ∀ v : Option I → ℝ, (∀ i, 0 ≤ v i) → ∃ c, (∑ i, v i*A c i) ≤ 0 := by
    intro e
    obtain ⟨p,hp,h1,he⟩ := Insertion.minimax A e
    apply fail
    refine ⟨fun c => p c*a c,fun c => mul_nonneg (hp c) ?_,?_,?_⟩
    · unfold a
      split
      · next hg => exact div_nonneg ht.le hg.le
      · exact le_rfl
    · intro i
      have l := he (some i)
      simp only [A,mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul,← mul_assoc] at l
      exact sub_nonpos.mp l
    · have l := he none
      simp only [A,mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul,← mul_assoc] at l
      exact sub_nonpos.mp l
  push Not at h
  obtain ⟨v,hv,e⟩ := h
  let u (i : I) := v (some i)
  let b := ∑ i, u i*w i
  let r (c : C) := ∑ i, u i * R c i
  have hb : 0 ≤ b := sum_nonneg fun i _ => mul_nonneg (hv _) (hw i)
  have l (c : C) (hc : 0 < g c) : 0 < t/g c*r c - b := by
    have q := e c
    rw [Fintype.sum_option] at q
    simp only [A,a,ite_eq_left hc,div_mul_cancel₀ _ hc.ne',sub_self,mul_zero,zero_add,
      mul_sub,sum_sub_distrib] at q
    unfold r b u
    rw [mul_sum]
    simpa only [mul_left_comm] using q
  obtain ⟨ε,he,small⟩ := uniform_pos (fun c => 0 < g c) (fun c => t/g c*r c-b) l
  have pos := add_pos_of_nonneg_of_pos hb he
  let m := t / (b+ε)
  have hm : 0 < m := div_pos ht pos
  refine ⟨fun i => m*u i,fun i => mul_nonneg hm.le (hv _),?_,?_⟩
  · intro c
    simp only [mul_assoc,← mul_sum]
    by_cases hc : 0 < g c
    · have k : b+ε ≤ t/g c*r c := by linarith only [small c hc]
      rw [div_mul_eq_mul_div] at k
      change g c ≤ t/(b+ε)*r c
      rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm (g c)]
      exact (le_div_iff₀ hc).mp k
    exact (le_of_not_gt hc).trans (mul_nonneg hm.le
      (sum_nonneg fun i _ => mul_nonneg (hv _) (hr c i)))
  · simp only [mul_assoc,← mul_sum]
    change t/(b+ε)*b < t
    rw [div_mul_eq_mul_div,div_lt_iff₀ pos]
    linarith [mul_pos ht he]

open AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V] {G : Graph V} {w : V → ℝ}
theorem game_dual (G : Graph V) (hw : Prob w) (L : (V → ℝ) → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (s : J → V → ℝ),
      Prob p ∧ (∀ j, Corner G w (s j)) ∧
      ∀ I, Independent G I → ∑ j, p j * bracket G w L (s j) I ≤ d G w L := by
  let S := {s : V → ℝ // Corner G w s}
  let K := {I : Finset V // Independent G I}
  let _ := Exchange.finite_vertices w (1/2)
  let _ : Finite S := Finite.of_injective (β := Exchange.vertices w (1/2)) (fun s : S =>
    ⟨s.val,s.property.1.1,s.property.1.2,s.property.2.1⟩)
    (by intro a b he; exact Subtype.ext (congrArg (fun v : Exchange.vertices w (1/2) => v.val) he))
  let _ : Fintype S := Fintype.ofFinite _
  obtain ⟨s,hs,fr,opt⟩ := Exchange.attained (ms G) (md G) (mn G) hw.1 hw.2
  have sc : Corner G w s := ⟨hs,fr,fun x hx => by
    have e := opt _ hx
    rw [eqCost,eqCost] at e
    exact e⟩
  let _ : Nonempty S := ⟨⟨s,sc⟩⟩
  let A (j : S) (k : K) := bracket G w L j.val k.val - d G w L
  have h (v : K → ℝ) (hv : ∀ k, 0 ≤ v k) : ∃ j, ∑ k, v k * A j k ≤ 0 := by
    by_contra! e
    let m := ∑ k, v k
    have pos : 0 < m := by
      by_contra! f
      have z (i) : v i = 0 := le_antisymm ((single_le_sum (f:=v) (fun k _ => hv k)
        (mem_univ i)).trans f) (hv i)
      simpa [z] using e ⟨s,sc⟩
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i : S => ∑ k, v k*A i k) univ_nonempty
    let b := ∑ k, v k*A j k
    have t : d G w L + b/m ∈ guarantees G w L := by
      refine ⟨K,inferInstance,fun k => v k / m,fun k => k.val,
        ⟨fun k => div_nonneg (hv k) pos.le,?_⟩,fun k => k.property,?_⟩
      · rw [←sum_div,div_self pos.ne']
      · intro x hx
        have l := hj ⟨x,hx⟩ (mem_univ _)
        change b ≤ ∑ k, v k*(bracket G w L x k.val - d G w L) at l
        simp only [mul_sub,sum_sub_distrib,←sum_mul] at l
        simp only [div_mul_eq_mul_div,←sum_div]
        rw [le_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
        unfold m
        linarith
    exact (not_lt_of_ge (le_csSup (game_bounded G hw L).1 t))
      (lt_add_of_pos_right _ (div_pos (e j) pos))
  obtain ⟨p,hp,h1,le⟩ := Insertion.minimax A h
  refine ⟨S,inferInstance,p,Subtype.val,⟨hp,h1⟩,fun j => j.property,?_⟩
  intro I hi
  have l := le ⟨I,hi⟩
  simp only [A,mul_sub,sum_sub_distrib,←sum_mul,h1,one_mul] at l
  exact sub_nonpos.mp l

def DualFailure (G : Graph V) (w : V → ℝ) (e : ℝ) :=
  ∀ s, Corner G w s → ∃ u v : V → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
    (∀ a b, Exchange.Legal (matrix G) s (w-s) a b →
      Exchange.B (matrix G) a b ≤ Exchange.dot a u + Exchange.dot b v) ∧
    Exchange.dot s u + Exchange.dot (w-s) v < Exchange.B (matrix G) s w - 2/25 - e

theorem failure_iff (G : Graph V) (w : V → ℝ) (e : ℝ) :
    ¬ Meets G w e ↔ DualFailure G w e := by
  constructor
  · intro fail s hs
    let C := Exchange.Column (matrix G) s (w-s)
    let _ : Nonempty C := by
      have a : Exchange.Ind (matrix G) (0 : V → ℝ) := by simp [Exchange.Ind]
      have l : Exchange.Legal (matrix G) s (w-s) 0 0 :=
        ⟨fun i => ⟨le_rfl,(hs.1.1 i).1⟩,fun i => ⟨le_rfl,sub_nonneg.mpr (hs.1.1 i).2⟩,rfl,a,a⟩
      refine ⟨⟨(0,0),l,?_⟩⟩
      apply card_le_one.mpr
      rintro (i|i) hi <;> simp [Exchange.free,Exchange.encode] at hi
    let r (c : C) : V ⊕ V → ℝ := Sum.elim c.val.1 c.val.2
    let t := Exchange.B (matrix G) s w - 2/25 - e
    let g (c : C) := Exchange.B (matrix G) c.val.1 c.val.2
    let W : V ⊕ V → ℝ := Sum.elim s (w-s)
    have hw : ∀ i, 0 ≤ W i := by
      rintro (i|i)
      · exact (hs.1.1 i).1
      · exact sub_nonneg.mpr (hs.1.1 i).2
    have hr : ∀ c i, 0 ≤ r c i := by
      rintro c (i|i)
      · exact (c.property.1.left i).1
      · exact (c.property.1.right i).1
    have f : ¬ ∃ z : C → ℝ, (∀ c, 0 ≤ z c) ∧
        (∀ i, (∑ c, z c*r c i) ≤ W i) ∧ t ≤ ∑ c, z c*g c := by
      rintro ⟨z,hz,le,h⟩
      exact fail ⟨s,hs,z,⟨hz,fun c => c.property.1,fun i => le (.inl i),fun i => le (.inr i)⟩,
        sub_le_comm.mp h⟩
    obtain ⟨p,hp,col,cost⟩ := alternative r W g t hw hr f
    let u i := p (.inl i)
    let v i := p (.inr i)
    refine ⟨u,v,fun i => hp _,fun i => hp _,?_,?_⟩
    · intro a b l
      have q := Exchange.lift_dual (mn G) l u v 0
      simp only [add_zero] at q
      apply q
      intro c
      have h := col c
      rw [Fintype.sum_sum_type] at h
      simpa only [r,g,u,v,Sum.elim_inl,Sum.elim_inr,Exchange.dot,mul_comm] using h
    · rw [Fintype.sum_sum_type] at cost
      simpa only [W,t,u,v,Sum.elim_inl,Sum.elim_inr,Exchange.dot,mul_comm] using cost
  · rintro h ⟨s,hs,z,p,le⟩
    obtain ⟨u,v,hu,hv,col,cost⟩ := h s hs
    have b := Exchange.dual p hu hv (fun c => col _ _ (p.legal c))
    linarith

theorem exact_obstruction (G : Graph V) (hw : Prob w) (L : (V → ℝ) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ¬ Meets G w (c*d G w L) ↔
    ∃ (d₀ : ℝ) (J : Type) (_ : Fintype J) (p : J → ℝ) (s : J → V → ℝ),
      Prob p ∧ (∀ j, Corner G w (s j)) ∧
      (∀ I, Independent G I → ∑ j, p j * bracket G w L (s j) I ≤ d₀) ∧
      DualFailure G w (c*d₀) := by
  constructor
  · intro h
    obtain ⟨J,inst,p,s,hp,hs,hi⟩ := game_dual G hw L
    exact ⟨d G w L,J,inst,p,s,hp,hs,hi,(failure_iff _ _ _).mp h⟩
  · rintro ⟨d₀,J,inst,p,s,hp,hs,hi,dual⟩
    have e := mul_le_mul_of_nonneg_left (upper_law hw hp hs hi).2 hc
    apply (failure_iff _ _ _).mpr
    intro x hx
    obtain ⟨u,v,hu,hv,col,cost⟩ := dual x hx
    exact ⟨u,v,hu,hv,col,cost.trans_le (sub_le_sub le_rfl e)⟩

end Slots
