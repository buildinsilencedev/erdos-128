import Clip
noncomputable section
namespace Hist
open Finset Classical AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V] {G : Graph V} {w s a b : V → ℝ} {L : (V → ℝ) → ℝ}

def Exclusion := ∀ ε : ℝ, 0 < ε → ∃ (τ : ℝ) (K : ℕ), 0 < τ ∧ 0 < K ∧ mesh K ≤ ε ∧
  ∀ (V : Type) [Fintype V] (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ),
    Base G w → Upper G w L → d G w L ≤ τ →
    ∀ l : Fin (K+1) → ℝ, (∀ j, 0 ≤ l j) → (∀ r, level (mesh K) l r ≤ 1) →
      Monotone (level (mesh K) l) →
      Covers G w L (fun t : {s // Corner G w s} => t.val) (level (mesh K) l) →
      ¬ Strict G w L (fun t : {s // Corner G w s} => t.val) ε (level (mesh K) l)

theorem weighted (ex : Exclusion) (G : Graph V) (hw : Prob w) : Has G w (1/2) (1/50) := by
  by_contra fail
  obtain ⟨B,hB,seq⟩ := Slots.reduction _ G w hw fail
  let ε := (B-1/50)/2
  have ep : 0 < ε := by unfold ε; linarith
  obtain ⟨τ,K,tp,kp,me,test⟩ := ex ε ep
  obtain ⟨δ,p,le,U,inst,A,v,F,base,upper,ins,low⟩ :=
    seq (min 1 (min (τ/2) ε)) (by positivity)
  obtain ⟨d1,dt,de⟩ := (show δ < 1 ∧ δ < τ/2 ∧ δ < ε by simpa [lt_min_iff] using le)
  have d2 : δ^2 ≤ δ := by nlinarith
  have d3 : δ^3 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right d2 p.le]
  have hv : Prob v := ⟨fun i => (base.2.1 i).le,base.2.2.1⟩
  have small : d A v F ≤ τ := by linarith [(game_estimate hv p ins).2]
  let S := {s : U → ℝ // Corner A v s}
  let _ := Exchange.finite_vertices v (1/2)
  let _ : Finite S := Finite.of_injective (β := Exchange.vertices v (1/2)) (fun s : S =>
    ⟨s.val,s.property.1.1,s.property.1.2,s.property.2.1⟩)
    (by intro a b he; exact Subtype.ext (congrArg (fun z : Exchange.vertices v (1/2) => z.val) he))
  let _ : Fintype S := Fintype.ofFinite _
  obtain ⟨s,hs,fr,opt⟩ := Exchange.attained (ms A) (md A) (mn A) hv.1 hv.2
  let _ : Nonempty S := ⟨⟨s,hs,fr,fun y hy => by
    have e := opt _ hy
    rw [eqCost,eqCost] at e
    exact e⟩⟩
  have ok : Pool A v F (fun t : S => t.val) K ε := by
    by_contra no
    obtain ⟨l,hl,cap,mon,cost,strict⟩ :=
      (boundedAlternative hv (fun t : S => t.property)).mp no
    exact test U A v F base upper small l hl cap mon cost strict
  have bad := sound hv upper (fun t : S => t.property) kp (fun t => low _ t.property) ok
  unfold ε at *
  linarith

-- Reuse the integer rounding argument from PackingGap with the new weighted implication.
theorem rounded (ex : Exclusion) (G : Graph V) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      Q G (fun i => if i ∈ S then 1 else 0) ≤ (Fintype.card V : ℝ)^2/50 := by
  let n : ℝ := Fintype.card V
  by_cases empty : Fintype.card V = 0
  · exact ⟨∅,by simp [empty],by simp [Q,E,empty]⟩
  have hn : 0 < n := by unfold n; exact_mod_cast Nat.pos_of_ne_zero empty
  let u : V → ℝ := fun _ => 1/n
  have hp : Prob u := ⟨fun _ => by dsimp [u]; positivity,by
    simp [u, nsmul_eq_mul]
    change n*n⁻¹=1
    field_simp⟩
  obtain ⟨x,x0,xu,xm,xq⟩ := weighted ex G hp
  obtain ⟨s,hs,hf,q⟩ := Exchange.cheaper (ms G) (md G) (mn G)
    (w:=u) (s:=x) ⟨fun i => ⟨x0 i,xu i⟩,xm⟩
  rw [eqCost,eqCost] at q
  let S := univ.filter fun i => s i = u i
  let b : V → ℝ := fun i => if i ∈ S then 1 else 0
  let y := n • s
  have yy (i : V) : y i = n*s i := rfl
  have le : b ≤ y := by
    intro i
    rw [yy]
    by_cases a : i ∈ S
    · rw [(mem_filter.mp a).2]
      simp only [b,a,ite_true,u]
      exact le_of_eq (by field_simp)
    · simp only [b,a,ite_false]
      exact mul_nonneg hn.le (hs.1 i).1
  have hb : 0 ≤ b := by intro i; dsimp [b]; split <;> norm_num
  have bm : M b = S.card := by simp [b,M]
  have ym : M y = n/2 := by
    rw [Mscale,show M s = 1/2 from hs.2]
    ring
  have low : M (y-b) < 1 := by
    have su : M (y-b) = ∑ i ∈ Exchange.free u s, (y-b) i := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro i _ hi
      by_cases e : s i = u i
      · have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,e⟩
        simp only [Pi.sub_apply,yy,e,b,mem,ite_true,u]
        field_simp
        ring
      · have a : i ∉ S := fun a => e (mem_filter.mp a).2
        have z : s i = 0 := le_antisymm (le_of_not_gt (fun lt =>
          hi (mem_filter.mpr ⟨mem_univ i,lt,lt_of_le_of_ne (hs.1 i).2 e⟩))) (hs.1 i).1
        simp [yy,b,a,z]
    rw [su]
    by_cases ne : (Exchange.free u s).Nonempty
    · obtain ⟨i,r⟩ := card_eq_one.mp (le_antisymm hf (card_pos.mpr ne))
      have hi := (mem_filter.mp (show i ∈ Exchange.free u s by rw [r]; simp)).2.2
      have lt : n*s i < 1 := by
        have t := (lt_div_iff₀ hn).mp (show s i < 1/n from hi)
        rwa [mul_comm]
      rw [r,sum_singleton,Pi.sub_apply,yy]
      linarith [show 0 ≤ b i from hb i]
    · simp [not_nonempty_iff_eq_empty.mp ne]
  rw [Msub,ym,bm] at low
  have top := Mmono le
  rw [bm,ym] at top
  have l : Fintype.card V < 2*S.card+2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) < 2*(S.card:ℝ)+2 by linarith)
  have h : 2*S.card ≤ Fintype.card V := by
    exact_mod_cast (show 2*(S.card:ℝ) ≤ (Fintype.card V : ℝ) by linarith)
  refine ⟨S,by omega,?_⟩
  have qle : Q G b ≤ Q G y := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_le_sum fun i _ => mul_le_mul (le i) (Dmono G le i) (D0 G hb i) (hb.trans le i)
  apply qle.trans
  rw [Qscale]
  exact (mul_le_mul_of_nonneg_left (q.trans xq) (sq_nonneg n)).trans (le_of_eq (by change n^2*(1/50)=n^2/50; ring))

theorem conditional (ex : Exclusion) (G : Graph V) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ edges G S ≤ Fintype.card V ^ 2 / 50 := by
  obtain ⟨S,h,c⟩ := rounded ex G
  rw [edge_identity] at c
  have a := (le_div_iff₀ (by norm_num : (0:ℝ)<50)).mp c
  refine ⟨S,h,(Nat.le_div_iff_mul_le (by decide : (0:ℕ)<50)).mpr ?_⟩
  exact_mod_cast a

end Hist
