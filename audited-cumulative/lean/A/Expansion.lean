import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

noncomputable section
open Finset
open scoped Classical
namespace AstraA
variable {V : Type*} [Fintype V]

structure Graph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {i j}, adj i j → adj j i
  free : ∀ {i j k}, adj i j → adj i k → adj j k → False

def M (x : V → ℝ) := ∑ i, x i
def cut (p : V → Prop) (x : V → ℝ) : V → ℝ := fun i => if p i then x i else 0
def D (G : Graph V) (x : V → ℝ) (i : V) := M (cut (G.adj i) x)
def E (G : Graph V) (x y : V → ℝ) := ∑ i, x i * D G y i
def Q (G : Graph V) (x : V → ℝ) := E G x x / 2
def Ind (G : Graph V) (x : V → ℝ) := ∀ i j, 0 < x i → 0 < x j → ¬G.adj i j
def MaxI (G : Graph V) (w : V → ℝ) (a : ℝ) :=
  (∃ x, 0 ≤ x ∧ x ≤ w ∧ Ind G x ∧ M x = a) ∧
  ∀ x, 0 ≤ x → x ≤ w → Ind G x → M x ≤ a
def Has (G : Graph V) (w : V → ℝ) (h b : ℝ) :=
  ∃ x, 0 ≤ x ∧ x ≤ w ∧ M x = h ∧ Q G x ≤ b
def Hered (G : Graph V) (w : V → ℝ) :=
  ∀ x, 0 ≤ x → x ≤ w → (∃ i, x i = 0 ∧ 0 < w i) →
    Has G x (M x / 2) (M x ^ 2 / 50)
def Fail (G : Graph V) (w : V → ℝ) := ¬ Has G w (1/2) (1/50)

variable {x y w : V → ℝ} {G : Graph V} {a b h : ℝ} {p : V → Prop}

omit [Fintype V] in
lemma cut0 (p : V → Prop) (hx : 0 ≤ x) : 0 ≤ cut p x := by
  intro i
  change 0 ≤ ite (p i) (x i) 0
  split <;> first | exact hx i | exact le_rfl

omit [Fintype V] in
lemma cutle (p : V → Prop) (hx : 0 ≤ x) : cut p x ≤ x := by
  intro i
  change ite (p i) (x i) 0 ≤ x i
  split <;> first | exact hx i | exact le_rfl

lemma Mmono (h : x ≤ y) : M x ≤ M y := sum_le_sum fun i _ => h i
lemma M0 (hx : 0 ≤ x) : 0 ≤ M x := sum_nonneg fun i _ => hx i
lemma Madd (x y : V → ℝ) : M (x+y) = M x + M y := by simp [M, sum_add_distrib]
lemma Msub (x y : V → ℝ) : M (x-y) = M x - M y := by simp [M, sum_sub_distrib]
lemma Mscale (t : ℝ) (x : V → ℝ) : M (t • x) = t * M x := by simp [M, mul_sum]
lemma D0 (G : Graph V) (hx : 0 ≤ x) (i : V) : 0 ≤ D G x i := M0 (cut0 _ hx)
lemma Dle (G : Graph V) (hx : 0 ≤ x) (i : V) : D G x i ≤ M x := Mmono (cutle _ hx)
lemma Dmono (G : Graph V) (h : x ≤ y) (i : V) : D G x i ≤ D G y i := by
  apply Mmono
  intro j
  simp only [cut]
  split <;> simp [h j]


lemma Esymm (G : Graph V) (x y : V → ℝ) : E G x y = E G y x := by
  simp only [E, D, M, cut, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show G.adj j i ↔ G.adj i j from ⟨G.symm,G.symm⟩]
  split <;> ring

lemma Eadd (G : Graph V) (x y z : V → ℝ) : E G (x+y) z = E G x z + E G y z := by
  simp [E,add_mul,sum_add_distrib]
lemma Esub (G : Graph V) (x y z : V → ℝ) : E G (x-y) z = E G x z - E G y z := by
  simp [E,sub_mul,sum_sub_distrib]
lemma Escale (G : Graph V) (t : ℝ) (x y : V → ℝ) : E G (t • x) y = t * E G x y := by
  simp [E,mul_sum,mul_assoc]
lemma Qadd (G : Graph V) (x y : V → ℝ) : Q G (x+y) = Q G x + E G x y + Q G y := by
  unfold Q
  rw [Eadd, Esymm G x (x+y), Esymm G y (x+y), Eadd, Eadd, Esymm G y x]
  ring
lemma Qsub (G : Graph V) (x y : V → ℝ) : Q G (x-y) = Q G x - E G x y + Q G y := by
  unfold Q
  rw [Esub, Esymm G x (x-y), Esymm G y (x-y), Esub, Esub, Esymm G y x]
  ring
lemma Qscale (G : Graph V) (t : ℝ) (x : V → ℝ) : Q G (t • x) = t^2 * Q G x := by
  unfold Q
  rw [Escale, Esymm, Escale]
  ring

lemma Ebound (hx : 0 ≤ x) (h : ∀ i, 0 < x i → D G y i ≤ a) :
    E G x y ≤ M x * a := by
  unfold E M
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rcases (show 0 ≤ x i from hx i).eq_or_lt with hi|hi
  · simp [←hi]
  exact mul_le_mul_of_nonneg_left (h i hi) hi.le

lemma Qind (hx : 0 ≤ x) (h : Ind G x) : Q G x = 0 := by
  unfold Q E
  suffices ∑ i, x i * D G x i = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro i _
  rcases (show 0 ≤ x i from hx i).eq_or_lt with hi|hi
  · simp [←hi]
  refine mul_eq_zero.mpr (.inr ?_)
  unfold D M
  apply sum_eq_zero
  intro j _
  simp only [cut]
  split
  · next he => exact le_antisymm (le_of_not_gt fun hj => h i j hi hj he) (hx j)
  · rfl

omit [Fintype V] in
lemma Nind (G : Graph V) (x : V → ℝ) (i : V) : Ind G (cut (G.adj i) x) := by
  intro j k hj hk
  simp only [cut] at hj hk
  split at hj <;> split at hk
  · exact G.free (by assumption) (by assumption)
  all_goals linarith

lemma degree (ha : MaxI G w a) (hw : 0 ≤ w) (i : V) : D G w i ≤ a :=
  ha.2 _ (cut0 _ hw) (cutle _ hw) (Nind _ _ _)

omit [Fintype V] in
lemma scale01 (hx : 0 ≤ x) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a • x ∧ a • x ≤ x := by
  constructor <;> intro i
  · exact mul_nonneg h0 (hx i)
  · exact mul_le_of_le_one_left (hx i) h1

lemma thin (hx : 0 ≤ x) (h0 : 0 ≤ h) (h1 : h ≤ M x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ M y = h := by
  rcases (h0.trans h1).eq_or_lt with he|he
  · exact ⟨0, le_rfl, hx, by simp [M, show h = 0 by linarith]⟩
  obtain ⟨hl,hu⟩ := scale01 hx (div_nonneg h0 he.le) ((div_le_iff₀ he).2 (by simpa))
  exact ⟨_,hl,hu,by rw [Mscale, div_mul_cancel₀ _ he.ne']⟩

lemma Has.weaken (hf : Has G w h a) (hab : a ≤ b) : Has G w h b := by
  obtain ⟨x,hx,hu,hm,hq⟩ := hf
  exact ⟨x,hx,hu,hm,hq.trans hab⟩


/-- Quota extension. A cheaper of a half and its complement suffices. -/
theorem quota {v : ℝ} (hw : 0 ≤ w) (hh : Has G w (M w/2) (M w^2/50))
    (hd : E G w w ≤ M w*a) (hv : 0 ≤ v) (hvu : v ≤ M w/2) :
    Has G w (M w/2+v) ((M w-2*v)^2/50 + v*a) := by
  by_cases he : M w = 0
  · have : v = 0 := by linarith
    simpa [this] using hh
  have hm := lt_of_le_of_ne (M0 hw) (Ne.symm he)
  obtain ⟨s,hs,hu,hsm,hq⟩ := hh
  have hx : ∃ x, 0 ≤ x ∧ x ≤ w ∧ M x = M w/2 ∧ Q G x ≤ M w^2/50 ∧ E G x w ≤ Q G w := by
    by_cases hc : E G s w ≤ Q G w
    · exact ⟨s, hs, hu, hsm,hq,hc⟩
    refine ⟨w-s,fun i => sub_nonneg.mpr (hu i),fun i => sub_le_self _ (hs i),by rw [Msub,hsm];ring,?_,?_⟩
    · rw [Qsub,Esymm G w s]
      linarith
    · rw [Esub]
      unfold Q at *
      linarith
  obtain ⟨x,hx,hxu,hxm,hxq,hxw⟩ := hx
  let t := 2*v/M w
  have ht : 0 ≤ t := div_nonneg (by linarith) hm.le
  have htu : t ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
  have htm : t*M w = 2*v := div_mul_cancel₀ _ he
  obtain ⟨hl,hl'⟩ := scale01 hx (sub_nonneg.mpr htu) (sub_le_self _ ht)
  obtain ⟨hr,hr'⟩ := scale01 hw ht htu
  refine ⟨(1-t) • x + t • w,fun i => add_nonneg (hl i) (hr i),?_,?_,?_⟩
  · intro i
    change (1-t)*x i + t*w i ≤ w i
    nlinarith [mul_le_mul_of_nonneg_left (hxu i) (sub_nonneg.mpr htu)]
  · rw [Madd,Mscale,Mscale,hxm]
    linarith
  · rw [Qadd,Qscale,Qscale,Escale,Esymm,Escale,Esymm G w x]
    have h1 := mul_le_mul_of_nonneg_left hxq (sq_nonneg (1-t))
    have h2 := mul_le_mul_of_nonneg_left hxw (mul_nonneg (sub_nonneg.mpr htu) ht)
    have h3 : t*Q G w ≤ v*a := by
      unfold Q
      have hk := mul_le_mul_of_nonneg_left hd ht
      rw [←mul_assoc,htm] at hk
      linarith
    have h4 : (1-t)^2*(M w^2/50) = (M w-2*v)^2/50 := by
      rw [←htm]; ring
    linarith

/-- Scalar obstruction in the middle range. Avoid endpoint convexity by
bounding (b-a) by b*(1-5α/3) and α-a by α*(1-5b/3). -/
lemma middle {a b α : ℝ} (hal : 4/25 < α) (ha : a < b)
    (hb : 0 < b) (hc : b*α ≤ 3/5*a) (hd : a ≤ α) :
    (1-2*b)^2/50 + (b-a)*(α-a)/2 ≤ 1/50 := by
  have h1 := mul_le_mul (show b-a ≤ b*(1-5*α/3) by linarith)
    (show α-a ≤ α*(1-5*b/3) by linarith) (sub_nonneg.mpr hd) (by nlinarith)
  have h2 : α*(1-5*α/3) ≤ 3/20 := by nlinarith [sq_nonneg (α-3/10)]
  have h3 : 0 ≤ 1-5*b/3 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < α by linarith)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hb.le h3)
  linarith [sq_nonneg b]

lemma upper {a b α : ℝ} (hal : 0 < α) (hb : 1/2 ≤ b) (hc : b*α ≤ 3/5*a)
    (hd : a ≤ α) (hr : 0 ≤ 1-a-b) :
    (1-b)*(1/2-(1-b))/2 + (1-a-b)*(α-a)/2 ≤ 1/50 := by
  have hv : 0 ≤ 3/5-b := by
    apply nonneg_of_mul_nonneg_right _ hal
    linarith
  have h1 : 1-a-b ≤ 1/2-5*α/6 := by nlinarith
  have h2 := mul_le_mul h1 (show α-a ≤ (5*α/3)*(3/5-b) by linarith)
    (sub_nonneg.mpr hd) (hr.trans h1)
  have h3 := mul_le_mul_of_nonneg_right (show (1/2-5*α/6)*(5*α/3) ≤ 1/8 by
    nlinarith [sq_nonneg (5*α/6-1/4)]) hv
  linarith [sq_nonneg (3/5-b)]


omit [Fintype V] in
lemma Ind.sub (hi : Ind G x) (hy : y ≤ x) : Ind G y :=
  fun i j h1 h2 => hi i j (h1.trans_le (hy i)) (h2.trans_le (hy j))

lemma Dpair (hx : 0 ≤ x) {i j : V} (hij : G.adj i j) : D G x i + D G x j ≤ M x := by
  unfold D
  rw [←Madd]
  apply Mmono
  intro k
  simp only [Pi.add_apply, cut]
  split
  · next hi =>
      split
      · next hj => exact (G.free hij hi hj).elim
      · simp
  · split
    · simp
    · simpa using (show 0 ≤ x k from hx k)

lemma pairSelect (ha : MaxI G w a)
    (hx : 0 ≤ x) (hxu : x ≤ w) (hax : a ≤ M x) (hxm : M x ≤ M w/2) :
    ∃ d, 0 ≤ d ∧ d ≤ w-x ∧ M d = M w-a-M x ∧
      ∀ i, 0 < d i → D G x i ≤ M x/2 := by
  let y := w-x
  have hy : 0 ≤ y := fun i => sub_nonneg.mpr (hxu i)
  let c := cut (fun i => M x / 2 < D G x i) y
  have hc : Ind G c := by
    intro i j hi hj he
    have hd := Dpair hx he
    simp only [c, cut] at hi hj
    split at hi <;> split at hj <;> linarith
  have hcm := ha.2 c (cut0 _ hy) ((cutle _ hy).trans fun i => sub_le_self _ (hx i)) hc
  have hl : 0 ≤ y-c := fun i => sub_nonneg.mpr (cutle _ hy i)
  have hh : M w-a-M x ≤ M (y-c) := by
    rw [Msub,show M y = M w-M x by unfold y; rw [Msub]]
    linarith
  obtain ⟨d,hd,hdu,hdm⟩ := thin hl (by linarith : 0 ≤ M w-a-M x) hh
  refine ⟨d,hd,hdu.trans (fun i => sub_le_self (y i) (cut0 _ hy i)),hdm,?_⟩
  intro i hi
  by_contra! he
  have h := hdu i
  simp [c,cut,he] at h
  linarith


lemma nonempty (hx' : 0 < M x) : ∃ i, 0 < x i := by
  by_contra! he
  have : M x ≤ 0 := sum_nonpos fun i _ => he i
  linarith

/-- A single good neighbourhood replaces two moment calculations in §4.5. -/
lemma good (G : Graph V) {d : V → ℝ} {t : ℝ} (hx : 0 ≤ x) (hx' : 0 < M x)
    (hd : 0 ≤ d) (hl : ∀ i, 0 < d i → t ≤ D G x i)
    (hu : ∀ i, 0 < d i → D G x i ≤ M x/2) :
    ∃ i, E G (cut (G.adj i) d) x - (t+M x/2)*D G d i ≤ -t*M d/2 := by
  let c := t+M x/2
  let y := fun i => d i * (D G x i - c)
  have hsum : E G y x ≤ M x * (-t*M d/2) := by
    unfold E
    rw [show M x * (-t*M d/2) = M d * (-t*M x/2) by ring]
    unfold M
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    dsimp [y,c]
    rcases (show 0 ≤ d i from hd i).eq_or_lt with he|he
    · simp [←he]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ he.le
    change _ ≤ -t*M x/2
    nlinarith [mul_nonneg (sub_nonneg.mpr (hl i he)) (sub_nonneg.mpr (hu i he))]
  have hrewrite (i : V) : D G y i = E G (cut (G.adj i) d) x - (t+M x/2)*D G d i := by
    change M (cut (G.adj i) y) = E G (cut (G.adj i) d) x - (t+M x/2)*M (cut (G.adj i) d)
    unfold E M
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    dsimp [y,c,cut,M]
    split <;> ring
  by_contra! hf
  obtain ⟨i,hi⟩ := nonempty hx'
  rw [Esymm] at hsum
  apply not_lt_of_ge hsum
  unfold E
  rw [show M x * (-t*M d/2) = ∑ j, x j * (-t*M d/2) by rw [←sum_mul];rfl]
  apply sum_lt_sum
  · intro j _
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left (hf j).le (hx j)
  · exact ⟨i,mem_univ i,by rw [hrewrite]; exact mul_lt_mul_of_pos_left (hf i) hi⟩


omit [Fintype V] in
lemma extend {z : V → ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : z ≤ w-x) :
    0 ≤ z+x ∧ z+x ≤ w :=
  ⟨fun i => add_nonneg (hz i) (hx i),fun i => le_sub_iff_add_le.mp (hu i)⟩

lemma greedy (G : Graph V) (hx : 0 ≤ x) (hu : x ≤ w) (hm : M x ≤ 1/2) (t : ℝ) :
    ∃ y, 0 ≤ y ∧ y ≤ w ∧ M x ≤ M y ∧ M y ≤ 1/2 ∧
      Q G y ≤ Q G x + t*(M y - M x) ∧
      (M y = 1/2 ∨ ∀ i, y i < w i → t ≤ D G y i) := by
  generalize he : (univ.filter fun i => x i < w i).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hp : ∀ i, x i < w i → t ≤ D G x i
    · exact ⟨x,hx,hu,le_rfl,hm,by simp,.inr hp⟩
    push Not at hp
    obtain ⟨i,hi,hp⟩ := hp
    let m := min (w i - x i) (1/2-M x)
    let z := fun j => if j = i then m else 0
    have hm0 : 0 ≤ m := le_min (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hm)
    have hz : 0 ≤ z := by intro j; dsimp [z]; split <;> simp [hm0]
    have hzu : z ≤ w-x := by
      intro j
      dsimp [z]
      split
      · next he => subst j; exact min_le_left _ _
      · exact sub_nonneg.mpr (hu j)
    have hzm : M z = m := by simp [M,z]
    have hzi : Ind G z := by
      intro j k hj hk e
      simp only [z] at hj hk
      split at hj <;> split at hk <;> try linarith
      subst j; subst k; exact G.free e e e
    have hq : Q G (z+x) ≤ Q G x + t*(M (z+x)-M x) := by
      rw [Qadd, Qind hz hzi,Madd]
      have he' : E G z x = m * D G x i := by simp [E,z,ite_mul]
      rw [he',hzm]
      nlinarith
    obtain ⟨hy,hyu⟩ := extend hx hz hzu
    have hym : M (z+x) ≤ 1/2 := by rw [Madd,hzm]; linarith [show m ≤ 1/2-M x from min_le_right _ _]
    have hyml : M x ≤ M (z+x) := by rw [Madd,hzm]; linarith
    rcases hym.eq_or_lt with h|h
    · exact ⟨_,hy,hyu,hyml,hym,hq,.inl h⟩
    have hsat : (z+x) i = w i := by
      rw [Madd,hzm] at h
      have hl : m < 1/2-M x := by linarith
      have he' : m = w i - x i := (min_choice _ _).resolve_right hl.ne
      simp [z,he']
    have hs : (univ.filter fun j => (z+x) j < w j).card < n := by
      rw [←he]
      apply card_lt_card
      constructor
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_left (hz j)) (mem_filter.mp hj).2⟩
      · intro hl
        exact (mem_filter.mp (hl (mem_filter.mpr ⟨mem_univ i,hi⟩))).2.ne hsat
    obtain ⟨y,h1,h2,h3,h4,h5,h6⟩ := ih _ hs hy hyu hym rfl
    exact ⟨y,h1,h2,hyml.trans h3,h4,by linarith,h6⟩


/-- Weighted large-set lemma. The seed x need not be independent. Its internal
cost stays in the budget. This avoids deletion and restoration entirely. -/
theorem large (ha : MaxI G w a) (hm : M w = 1)
    (hx : 0 ≤ x) (hxu : x ≤ w) (hax : a ≤ M x) (hxm : M x ≤ 1/2)
    (hxl : 3/8 ≤ M x) :
    Has G w (1/2) (Q G x + M x*(1/2-M x)/2) := by
  let t := 1/2-M x
  obtain ⟨y,hy,hyu,hyl,hym,hyq,stop⟩ := greedy G hx hxu hxm t
  let u := 1/2-M y
  have ht : 0 ≤ t := sub_nonneg.mpr hxm
  have hu : 0 ≤ u := sub_nonneg.mpr hym
  have hut : u ≤ t := by unfold t u; linarith
  have hc : Q G y + M y*u/2 ≤ Q G x + M x*t/2 := by
    have h1 : 0 ≤ (M y-M x)*(M y+3*M x-3/2) :=
      mul_nonneg (by linarith) (by linarith)
    unfold u t at *
    linarith
  apply Has.weaken _ hc
  rcases stop with he|stop
  · exact ⟨y,hy,hyu,he,by simp [u,he]⟩
  obtain ⟨d,hd,hdu,hdm,hdp⟩ := pairSelect ha hy hyu (hax.trans hyl) (by linarith)
  rw [hm] at hdm
  have hl : ∀ i, 0 < d i → t ≤ D G y i := by
    intro i hi
    exact stop i (sub_pos.mp (hi.trans_le (hdu i)))
  obtain ⟨i,hi⟩ := good G hy (by linarith) hd hl hdp
  let e := cut (G.adj i) d
  have he : 0 ≤ e := cut0 _ hd
  have heu : e ≤ d := cutle _ hd
  have hei : Ind G e := Nind _ _ _
  by_cases h : u ≤ M e
  · obtain ⟨z,hz,hzu,hzm⟩ := thin he hu h
    obtain ⟨h1,h2⟩ := extend hy hz (hzu.trans (heu.trans hdu))
    refine ⟨_,h1,h2,by rw [Madd,hzm]; unfold u; ring,?_⟩
    rw [Qadd,Qind hz (hei.sub hzu)]
    have hb := Ebound hz (fun j hj => hdp j (hj.trans_le ((hzu.trans heu) j)))
    rw [hzm] at hb
    linarith
  have hd' : t+u ≤ M d := by unfold t u; linarith
  have hr : 0 ≤ d-e := fun j => sub_nonneg.mpr (heu j)
  obtain ⟨f,hf,hfu,hfm⟩ := thin hr (show 0 ≤ u-M e by linarith) (by rw [Msub]; linarith)
  have hfd : f ≤ d := hfu.trans fun j => sub_le_self _ (he j)
  have hz : 0 ≤ f+e := fun j => add_nonneg (hf j) (he j)
  have hzu : f+e ≤ d := fun j => le_sub_iff_add_le.mp (hfu j)
  obtain ⟨h1,h2⟩ := extend hy hz (hzu.trans hdu)
  refine ⟨_,h1,h2,by rw [Madd,Madd,hfm]; unfold u;ring,?_⟩
  rw [Qadd,Qadd,Qind he hei,Eadd]
  have hb := Ebound hf (fun j hj => hdp j (hj.trans_le (hfd j)))
  have hfe := Ebound hf (fun j _ => Dle G he j)
  have hff : Q G f ≤ M f*M f/2 := by
    unfold Q
    exact div_le_div_of_nonneg_right (Ebound hf (fun j _ => Dle G hf j)) (by norm_num)
  rw [hfm] at hb hfe hff
  change E G e y - (t+M y/2)*M e ≤ -t*M d/2 at hi
  linarith only [hi,hb,hfe,hff,mul_le_mul_of_nonneg_left hd' ht,
    sq_nonneg (M e-u), mul_nonneg (sub_nonneg.mpr hut) (show 0 ≤ u-M e by linarith),
    mul_nonneg ht (sub_nonneg.mpr hut)]


theorem razborov (ha : MaxI G w a) (hm : M w = 1) (hb : 3/8 ≤ b) (hu : b ≤ 1/2)
    (hba : b ≤ a) : Has G w (1/2) (b*(1/2-b)/2) := by
  obtain ⟨x,hx,hxu,hxi,hxm⟩ := ha.1
  by_cases h : M x ≤ 1/2
  · have hl := large ha hm hx hxu hxm.ge h (by linarith)
    rw [Qind hx hxi] at hl
    apply hl.weaken
    nlinarith [mul_nonneg (show 0 ≤ M x-b by linarith) (show 0 ≤ M x+b-1/2 by linarith)]
  · obtain ⟨z,hz,hzu,hzm⟩ := thin hx (by norm_num : (0:ℝ) ≤ 1/2) (by linarith)
    refine ⟨z,hz,hzu.trans hxu,hzm,?_⟩
    rw [Qind hz (hxi.sub hzu)]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)

theorem bounds (ha : MaxI G w a) (hm : M w = 1) (hw : 0 ≤ w) (hf : Fail G w) :
    4/25 < a ∧ a < 2/5 := by
  constructor <;> by_contra! hh <;> apply hf
  · obtain ⟨h1,h2⟩ := scale01 hw (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine ⟨_,h1,h2,by rw [Mscale,hm,mul_one],?_⟩
    rw [Qscale]
    unfold Q
    have h := Ebound hw (fun i _ => degree ha hw i)
    rw [hm] at h
    linarith
  · exact (razborov ha hm (by norm_num) (by norm_num) hh).weaken (by norm_num)

def Near (G : Graph V) (x : V → ℝ) (j : V) := ∃ i, 0 < x i ∧ G.adj i j

lemma disjoint_cost {r : V → ℝ} (hi : Ind G x) (hy : y ≤ x)
    (hy0 : 0 ≤ y) (hr : 0 ≤ r) (hn : ∀ j, 0 < r j → ¬ Near G x j) :
    Q G (r+y) ≤ Q G r := by
  rw [Qadd, Qind hy0 (hi.sub hy)]
  have he : E G r y ≤ M r*0 := by
    apply Ebound hr
    intro i hri
    apply sum_nonpos
    intro j _
    simp only [cut]
    split
    · next h => exact le_of_not_gt fun hj => hn i hri ⟨j,hj.trans_le (hy j),G.symm h⟩
    · exact le_rfl
  linarith


theorem expansion {α : ℝ} (ha : MaxI G w α) (hm : M w = 1) (hw : 0 ≤ w)
    (hf : Fail G w) (hh : Hered G w) (hx : 0 ≤ x) (hxu : x ≤ w)
    (hi : Ind G x) (hxp : 0 < M x) (hsat : ∀ i, 0 < x i → x i = w i) :
    3/(5*α)*M x < M (cut (Near G x) w) := by
  obtain ⟨hal,hau⟩ := bounds ha hm hw hf
  have hap : 0 < α := by linarith
  let n := cut (Near G x) w
  have hn : 0 ≤ n := cut0 _ hw
  have hnu : n ≤ w := cutle _ hw
  let r := (w-n)-x
  have hr : 0 ≤ r := by
    intro i
    apply sub_nonneg.mpr
    change x i ≤ w i - (if Near G x i then w i else 0)
    split
    · next he =>
        obtain ⟨j,hj,hji⟩ := he
        rw [sub_self]
        exact le_of_not_gt (fun hp => hi j i hj hp hji)
    · simpa using (hxu i)
  have hru : r ≤ w := fun i => (sub_le_self (w i - n i) (hx i)).trans (sub_le_self _ (hn i))
  have he : r+x = w-n := sub_add_cancel _ _
  have hupper : r+x ≤ w := by rw [he]; exact fun i => sub_le_self _ (hn i)
  have hrm : M r = 1-M x-M n := by unfold r;rw [Msub,Msub,hm];ring
  have hrn : ∀ j, 0 < r j → ¬ Near G x j := by
    intro j hj hn'
    simp [r,n,cut,hn'] at hj
    exact not_lt_of_ge (hx j) hj
  have hrd : ∀ i, 0 < r i → D G r i ≤ α-M x := by
    intro i _
    let d := cut (G.adj i) r
    have hd : 0 ≤ d := cut0 _ hr
    have hdu : d ≤ r := cutle _ hr
    have hd' : Ind G d := Nind _ _ _
    have hdi : Ind G (d+x) := by
      intro j k hj hk hjk
      simp only [Pi.add_apply] at hj hk
      by_cases hjd : 0 < d j <;> by_cases hkd : 0 < d k
      · exact hd' j k hjd hkd hjk
      · exact hrn j (hjd.trans_le (hdu j)) ⟨k,by linarith,G.symm hjk⟩
      · exact hrn k (hkd.trans_le (hdu k)) ⟨j,by linarith,hjk⟩
      · exact hi j k (by linarith) (by linarith) hjk
    have hl := ha.2 (d+x) (fun j => add_nonneg (hd j) (hx j))
      (fun j => (add_le_add_left (hdu j) (x j)).trans (hupper j)) hdi
    rw [Madd] at hl
    exact le_sub_iff_add_le.mpr hl
  have hrh : Has G r (M r/2) (M r^2/50) := by
    obtain ⟨i,hi'⟩ := nonempty hxp
    refine hh _ hr hru ⟨i,?_,hi'.trans_le (hxu i)⟩
    have hi'' := hupper i
    change r i+x i ≤ w i at hi''
    exact le_antisymm (by linarith [hsat i hi']) (hr i)
  have hjoin : ∀ s y, 0 ≤ s → s ≤ r → 0 ≤ y → y ≤ x → M s+M y = 1/2 →
      Q G s ≤ 1/50 → False := by
    intro s y hs hsu hy hyu hsmy hq
    apply hf
    exact ⟨s+y,fun i => add_nonneg (hs i) (hy i),
      fun i => (add_le_add (hsu i) (hyu i)).trans (hupper i),
      by rwa [Madd], (disjoint_cost hi hyu hy hs (fun j hj => hrn j (hj.trans_le (hsu j)))).trans hq⟩
  have hxa := ha.2 x hx hxu hi
  by_contra! hbad
  change M n ≤ _ at hbad
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 5*α)] at hbad
  have hc : M n*α ≤ 3/5*M x := by linarith
  have hnp := M0 hn
  have hrp := M0 hr
  by_cases h : M n ≤ M x
  · obtain ⟨s,hs,hsu,hsm,hq⟩ := hrh
    obtain ⟨y,hy,hyu,hym⟩ := thin hx (show 0 ≤ (M x+M n)/2 by linarith) (by linarith)
    exact hjoin s y hs hsu hy hyu (by linarith) (by nlinarith [show M r ≤ 1 by linarith])
  by_cases h' : M n ≤ 1/2
  · obtain ⟨s,hs,hsu,hsm,hq⟩ := quota hr hrh (Ebound hr hrd)
      (show 0 ≤ (M n-M x)/2 by linarith) (by linarith)
    apply hjoin s x hs hsu hx le_rfl (by linarith)
    rw [hrm] at hq
    linarith [middle hal (lt_of_not_ge h) (by linarith) hc hxa]
  have hnu' : M n ≤ 3/5 := by
    apply le_of_mul_le_mul_right _ hap
    linarith
  have hm' : M (r+x) = 1-M n := by rw [Madd,hrm]; ring
  have hl := large ha hm (show 0 ≤ r+x from fun j => add_nonneg (hr j) (hx j))
    hupper (by linarith) (by linarith) (by linarith)
  apply hf
  apply hl.weaken
  have hq := disjoint_cost hi le_rfl hx hr hrn
  have hq' : Q G r ≤ M r*(α-M x)/2 :=
    div_le_div_of_nonneg_right (Ebound hr hrd) (by norm_num)
  rw [hrm] at hq'
  rw [hm']
  linarith [upper hap (by linarith : 1/2 ≤ M n) hc hxa (by linarith)]


/-- Weighted Mantel by splitting off one maximum-degree neighbourhood. -/
theorem mantel (G : Graph V) (hw : 0 ≤ w) : E G w w ≤ M w*(M w/2) := by
  by_cases hp : 0 < M w
  · obtain ⟨i,_⟩ := nonempty hp
    obtain ⟨j,_,hj⟩ := exists_max_image univ (D G w) ⟨i,mem_univ i⟩
    let x := cut (G.adj j) w
    have hx : 0 ≤ x := cut0 _ hw
    have hr : 0 ≤ w-x := fun k => sub_nonneg.mpr (cutle _ hw k)
    have h1 : E G (w-x) w ≤ M (w-x)*M x :=
      Ebound hr (fun k _ => hj k (mem_univ k))
    have h2 := Ebound hx (fun k _ => Dle G hr k)
    have he : E G x x = 0 := by
      have hq : Q G x = 0 := Qind hx (Nind _ _ _)
      unfold Q at hq
      linarith
    rw [Esub,Msub] at h1
    rw [Esymm,Esub,Msub,Esymm G w x] at h2
    linarith [sq_nonneg (M w - 2*M x)]
  · have he : M w = 0 := le_antisymm (le_of_not_gt hp) (M0 hw)
    have h := Ebound hw (fun k _ => Dle G hw k)
    rw [he] at h ⊢
    linarith

theorem quota4 {v : ℝ} (hw : 0 ≤ w) (hh : Has G w (M w/2) (M w^2/50))
    (ha : MaxI G w a) (hv : 0 ≤ v) (hvu : v ≤ M w/2) :
    Has G w (M w/2+v) ((M w-2*v)^2/50 + v*min a (M w/2)) := by
  apply quota hw hh _ hv hvu
  rcases min_choice a (M w/2) with he|he <;> rw [he]
  · exact Ebound hw (fun i _ => degree ha hw i)
  · exact mantel G hw

theorem existsMaxI (G : Graph V) (hw : 0 ≤ w) : ∃ a, MaxI G w a := by
  let F := fun S : Finset V => cut (· ∈ S) w
  let T := univ.filter fun S : Finset V => Ind G (F S)
  have ht : T.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i j hi
    simp [F,cut] at hi
  obtain ⟨S,hs,hmax⟩ := exists_max_image T (fun R => M (F R)) ht
  refine ⟨M (F S),⟨F S,cut0 _ hw,cutle _ hw,(mem_filter.mp hs).2,rfl⟩,?_⟩
  intro y hy hyu hi
  let R := univ.filter fun i => 0 < y i
  have hr : Ind G (F R) := by
    intro i j h1 h2
    simp only [F,cut,R,mem_filter,mem_univ,true_and] at h1 h2
    split at h1 <;> split at h2
    · exact hi i j (by assumption) (by assumption)
    all_goals linarith
  apply le_trans _ (hmax R (mem_filter.mpr ⟨mem_univ _,hr⟩))
  apply Mmono
  intro i
  simp only [F,cut,R,mem_filter,mem_univ,true_and]
  split
  · exact hyu i
  · exact le_of_not_gt (by assumption)
end AstraA

