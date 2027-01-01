import Bridge
import Mathlib.Algebra.Order.Archimedean.Real.Basic
noncomputable section
namespace PackingGap
open AstraA Checkpoint Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {w : V → ℝ}
def Corner (G : Graph V) (w s : V → ℝ) :=
  Exchange.Half w s ∧ (Exchange.free w s).card ≤ 1 ∧
  ∀ t, Exchange.Half w t → Q G s ≤ Q G t

def Upper (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) :=
  ∀ s, Corner G w s →
    (∃ i, s i < w i ∧ D G s i = L s) ∧ ∀ i, s i < w i → L s ≤ D G s i

def Independent (G : Graph V) (I : Finset V) :=
  ∀ i ∈ I, ∀ j ∈ I, ¬ G.adj i j
def price (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) (s : V → ℝ) :=
  ∑ i, w i * max (L s - D G s i) 0
def hinge (L : (V → ℝ) → ℝ) (s : V → ℝ) (I : Finset V) :=
  max (L s - ∑ i ∈ I, s i) 0
def bracket (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) (s : V → ℝ) (I : Finset V) :=
  price G w L s - hinge L s I
def Prob {J : Type} [Fintype J] (p : J → ℝ) := (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

-- Allow repeated independent sets. This is a finite mixture, indexed by any finite type.
def guarantees (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) : Set ℝ :=
  {x | ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (I : J → Finset V),
    Prob p ∧ (∀ j, Independent G (I j)) ∧
    ∀ s, Corner G w s → x ≤ ∑ j, p j * bracket G w L s (I j)}
def d (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) := sSup (guarantees G w L)

variable {L : (V → ℝ) → ℝ}
theorem zero_guaranteed (G : Graph V) (L : (V → ℝ) → ℝ) (hw : Prob w) :
    0 ∈ guarantees G w L := by
  refine ⟨V, inferInstance, w, fun i => univ.filter (G.adj i), hw, ?_, ?_⟩
  · intro i a ha b hb
    exact G.free (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · intro s _
    simp only [bracket, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul]
    exact sub_nonneg.mpr (le_of_eq (by simp [hinge,price,D,M,cut,sum_filter]))

theorem upper_law {J : Type} [Fintype J] {p : J → ℝ} {s : J → V → ℝ} {u : ℝ}
    (hw : Prob w) (hp : Prob p) (hs : ∀ j, Corner G w (s j))
    (h : ∀ I, Independent G I → ∑ j, p j * bracket G w L (s j) I ≤ u) :
    0 ≤ d G w L ∧ d G w L ≤ u := by
  have H : ∀ x ∈ guarantees G w L, x ≤ u := by
    rintro x ⟨K, _, q, I, hq, hi, hx⟩
    calc
      x = ∑ j, p j * x := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ ∑ j, p j * ∑ k, q k * bracket G w L (s j) (I k) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx _ (hs j)) (hp.1 j)
      _ = ∑ k, q k * ∑ j, p j * bracket G w L (s j) (I k) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ ≤ ∑ k, q k * u := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (h _ (hi k)) (hq.1 k)
      _ = u := by rw [← sum_mul,hq.2,one_mul]
  have hz := zero_guaranteed G L hw
  exact ⟨le_csSup ⟨u,fun _ h => H _ h⟩ hz, csSup_le ⟨0,hz⟩ H⟩

-- (A) with kappa written as the expected weighted price.
def Insertion (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) (δ : ℝ) :=
  ∃ (D₀ : Finset V) (J : Type) (_ : Fintype J) (p : J → ℝ) (s : J → V → ℝ),
    (∑ i ∈ D₀, w i) < δ^2 ∧ Prob p ∧ (∀ j, Corner G w (s j)) ∧
    ∀ I, Independent G I →
      (∑ j, p j * price G w L (s j)) - δ * (1 - ∑ i ∈ D₀, w i) -
      (∑ j, p j * ∑ i ∈ I ∩ D₀, s j i) ≤ ∑ j, p j * hinge L (s j) I

theorem game_estimate {δ : ℝ} (hw : Prob w) (hδ : 0 < δ) (hA : Insertion G w L δ) :
    0 ≤ d G w L ∧ d G w L < δ + δ^2 := by
  obtain ⟨T,J,_,p,s,hm,hp,hs,h⟩ := hA
  let m := ∑ i ∈ T, w i
  have hn : 0 ≤ m := sum_nonneg fun i _ => hw.1 i
  have hb (I : Finset V) (hi : Independent G I) :
      ∑ j, p j * bracket G w L (s j) I ≤ δ*(1-m)+m := by
    have aux (j : J) : ∑ i ∈ I ∩ T, s j i ≤ m :=
      (sum_le_sum (s := I ∩ T) fun i _ => ((hs j).1.1 i).2).trans
        (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hw.1 i))
    have H : ∑ j, p j * ∑ i ∈ I ∩ T, s j i ≤ m := by
      apply (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (aux j) (hp.1 j)).trans
      rw [←sum_mul,hp.2,one_mul]
    simp only [bracket,mul_sub,sum_sub_distrib]
    dsimp [m] at *
    linarith [h I hi]
  obtain ⟨l,u⟩ := upper_law hw hp hs hb
  change m < δ^2 at hm
  exact ⟨l, by nlinarith [mul_nonneg hδ.le hn]⟩

def Base (G : Graph V) (w : V → ℝ) :=
  Saturated G ∧ (∀ i, 0 < w i) ∧ M w = 1 ∧
  ∃ α, MaxI G w α ∧ 4/25 < α ∧ α < 2/5 ∧ Profiles G w ∧ Expands G w α

def Meets (G : Graph V) (w : V → ℝ) (e : ℝ) :=
  ∃ s, Corner G w s ∧ ∃ z : Exchange.Vec (Exchange.Column (matrix G) s (w-s)),
      Exchange.Pack (matrix G) s (w-s) z Exchange.ca Exchange.cb ∧
      Exchange.B (matrix G) s w - 2/25 -
        Exchange.gain (matrix G) z Exchange.ca Exchange.cb ≤ e

theorem cost_bound {e b : ℝ} (hm : M w = 1)
    (hb : ∀ s, Corner G w s → b ≤ Q G s) (h : Meets G w e) : 4*(b-1/50) ≤ e := by
  obtain ⟨s,hs,z,p,he⟩ := h
  have hg := Exchange.optimum_bound (ms G) (md G) (mn G) hm hs.1
    (fun t ht => by rw [eqCost,eqCost]; exact hs.2.2 _ ht) p
  rw [eqCost] at hg
  linarith [hb s hs]

def R (f : ℝ → ℝ) :=
  ∀ (V : Type) [Fintype V] (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ),
    Base G w → Upper G w L → Meets G w (f (d G w L))

def Vanishes (f : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ x, 0 ≤ x → x < η → f x < ε

theorem linear_vanishes {C : ℝ} (hc : 0 ≤ C) : Vanishes (fun x => C*x) := by
  intro ε he
  have cp : 0 < C+1 := by linarith
  refine ⟨ε/(C+1),div_pos he cp,fun x hx h => ?_⟩
  linarith [(lt_div_iff₀ cp).mp h]

-- The required output of §3. B need only bound the strict failure away from the budget.
def Sequence (B : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
  ∃ (V : Type) (_ : Fintype V) (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ),
     Base G w ∧ Upper G w L ∧ Insertion G w L δ ∧
     ∀ s, Corner G w s → B - δ^3 ≤ Q G s

theorem limit_bound {B : ℝ} {f : ℝ → ℝ} (hv : Vanishes f) (hr : R f)
    (seq : Sequence B) : B ≤ 1/50 := by
  by_contra! H
  obtain ⟨η,hη,hf⟩ := hv (B-1/50) (by linarith)
  obtain ⟨δ,hδ,small,V,_,G,w,L,base,upper,ins,lower⟩ :=
    seq (min 1 (min (η/2) ((B-1/50)/2))) (by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp small
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
  have hsq : δ^2 ≤ δ := by nlinarith
  have hcu : δ^3 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le]
  obtain ⟨lo,hi⟩ := game_estimate ⟨fun i => (base.2.1 i).le, base.2.2.1⟩ hδ ins
  have a := hf _ lo (by linarith : d G w L < η)
  have b := cost_bound base.2.2.1 lower (hr V G w L base upper)
  linarith

def Reduction :=
  ∀ (V : Type) [Fintype V] (G : Graph V) (w : V → ℝ),
    Prob w → Fail G w → ∃ B : ℝ, 1/50 < B ∧ Sequence B

theorem conditional {f : ℝ → ℝ} (red : Reduction) (hv : Vanishes f) (hr : R f)
    (G : Graph V) (hw : Prob w) : Has G w (1/2) (1/50) := by
  by_contra fail
  obtain ⟨_,h,seq⟩ := red V G w hw fail
  exact (not_lt_of_ge (limit_bound hv hr seq)) h

theorem linear {C : ℝ} (red : Reduction) (hc : 0 ≤ C) (hr : R (fun x => C*x))
    (G : Graph V) (hw : Prob w) : Has G w (1/2) (1/50) :=
  conditional red (linear_vanishes hc) hr G hw
end PackingGap

namespace PackingGap
open AstraA Checkpoint Finset
open scoped Classical
variable {V : Type} [Fintype V] {w : V → ℝ}

theorem upper_exists (G : Graph V) (hw : Prob w) : ∃ L, Upper G w L := by
  have hex (s : V → ℝ) : ∃ l : ℝ, Corner G w s →
      (∃ i, s i < w i ∧ D G s i = l) ∧ ∀ i, s i < w i → l ≤ D G s i := by
    by_cases h : Corner G w s
    · have ne : (univ.filter fun i => s i < w i).Nonempty := by
        by_contra bad
        have le : ∑ i, w i ≤ ∑ i, s i := sum_le_sum fun i _ =>
          le_of_not_gt (fun lt => bad ⟨i,mem_filter.mpr ⟨mem_univ i,lt⟩⟩)
        linarith [hw.2,h.1.2]
      obtain ⟨i,hi,m⟩ := exists_min_image _ (D G s) ne
      exact ⟨_,fun _ => ⟨⟨i,(mem_filter.mp hi).2,rfl⟩,fun j hj =>
        m j (mem_filter.mpr ⟨mem_univ j,hj⟩)⟩⟩
    · exact ⟨0,fun a => (h a).elim⟩
  exact ⟨fun s => (hex s).choose,fun s => (hex s).choose_spec⟩

theorem game_bounded (G : Graph V) (hw : Prob w) (L : (V → ℝ) → ℝ) :
    BddAbove (guarantees G w L) ∧ 0 ≤ d G w L := by
  obtain ⟨s,hs,fr,opt⟩ := Exchange.attained (ms G) (md G) (mn G) hw.1 hw.2
  have hc : Corner G w s := ⟨hs,fr,fun t ht => by
    have a := opt t ht
    rw [eqCost,eqCost] at a
    exact a⟩
  have bd : BddAbove (guarantees G w L) := by
    refine ⟨price G w L s,?_⟩
    rintro x ⟨J,_,p,I,hp,_,hx⟩
    apply (hx s hc).trans
    simp only [bracket,mul_sub,sum_sub_distrib,←sum_mul,hp.2,one_mul]
    exact sub_le_self _ (sum_nonneg fun j _ => mul_nonneg (hp.1 j) (le_max_right _ _))
  exact ⟨bd,le_csSup bd (zero_guaranteed G L hw)⟩

theorem finite_half {f : ℝ → ℝ} (red : Reduction) (hv : Vanishes f) (hr : R f)
    (G : Graph V) :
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
  obtain ⟨x,x0,xu,xm,xq⟩ := conditional red hv hr G hp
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
end PackingGap
namespace PackingGap
open AstraA Checkpoint Finset
open scoped Classical
variable {V : Type} [Fintype V]

def edges (G : Graph V) (S : Finset V) :=
  ∑ i : V, ∑ j : V, if i ∈ S ∧ j ∈ S ∧ G.adj i j ∧
    Fintype.equivFin V i < Fintype.equivFin V j then (1 : ℕ) else 0

theorem edge_identity (G : Graph V) (S : Finset V) :
    Q G (fun i => if i ∈ S then 1 else 0) = (edges G S : ℝ) := by
  let b (i : V) : ℝ := if i ∈ S then 1 else 0
  let e (i j : V) : ℝ := if i ∈ S ∧ j ∈ S ∧ G.adj i j ∧
    Fintype.equivFin V i < Fintype.equivFin V j then 1 else 0
  have H (i j : V) : b i * (if G.adj i j then b j else 0) = e i j + e j i := by
    have a : G.adj j i ↔ G.adj i j := ⟨G.symm,G.symm⟩
    by_cases h : G.adj i j
    · have ne : Fintype.equivFin V i ≠ Fintype.equivFin V j :=
        fun t => by
          have eq := (Fintype.equivFin V).injective t
          subst j
          exact G.free h h h
      rcases lt_or_gt_of_ne ne with l|l <;>
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [a,b,e,hi,hj,h,l,not_lt.mpr l.le]
    · simp [a,e,h]
  have he : (edges G S : ℝ) = ∑ i, ∑ j, e i j := by
    simp [edges,e]
  change (∑ i, b i * ∑ j, if G.adj i j then b j else 0) / 2 = _
  simp only [mul_sum,H,sum_add_distrib]
  rw [he, sum_comm (f:=fun i j => e j i)]
  ring

theorem finite_conjecture {f : ℝ → ℝ} (red : Reduction) (hv : Vanishes f)
    (hr : R f) (G : Graph V) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ edges G S ≤ Fintype.card V ^ 2 / 50 := by
  obtain ⟨S,h,c⟩ := finite_half red hv hr G
  rw [edge_identity] at c
  have a := (le_div_iff₀ (by norm_num : (0:ℝ)<50)).mp c
  refine ⟨S,h,(Nat.le_div_iff_mul_le (by decide : (0:ℕ)<50)).mpr ?_⟩
  exact_mod_cast a
end PackingGap
namespace PackingGap
open AstraA Checkpoint Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {w s : V → ℝ} {L : (V → ℝ) → ℝ}

theorem upper_valid (hm : M w = 1) (hL : Upper G w L) (hs : Corner G w s) :
    (∀ i, 0 < s i → D G s i ≤ L s) ∧ (∀ i, s i < w i → L s ≤ D G s i) := by
  refine ⟨?_,(hL s hs).2⟩
  obtain ⟨j,hj,hj'⟩ := (hL s hs).1
  obtain ⟨l,lo,hi⟩ := Exchange.order (ms G) (md G) (mn G) hm hs.1
    (fun t ht => by rw [eqCost,eqCost]; exact hs.2.2 t ht)
  intro i hi'
  have a := (lo i hi').trans (hi j (sub_pos.mpr hj))
  rw [←hj']
  simpa [D,M,cut,Exchange.deg,matrix,ite_mul] using a

theorem price_formula (hm : M w = 1) (hL : Upper G w L) (hs : Corner G w s) :
    price G w L s = L s / 2 - 2 * Q G s := by
  obtain ⟨a,b⟩ := upper_valid hm hL hs
  have eq : price G w L s = (∑ i, s i)*L s - E G s s := by
    unfold price E
    rw [sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases (hs.1.1 i).2.eq_or_lt with h|h
    · rcases (hs.1.1 i).1.eq_or_lt with z|z
      · rw [←h,←z]; ring
      · rw [←h,max_eq_left (sub_nonneg.mpr (a i z))]; ring
    · rw [max_eq_right (sub_nonpos.mpr (b i h))]
      rcases (hs.1.1 i).1.eq_or_lt with z|z
      · rw [←z]; ring
      · rw [le_antisymm (a i z) (b i h)]; ring
  rw [eq,hs.1.2,Q]
  ring
end PackingGap
