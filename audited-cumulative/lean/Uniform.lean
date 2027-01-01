import Saving
import Marginal
import Host
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

open Hist
structure ListData (η t : ℝ) where
  V : Type
  [fv : Fintype V]
  G : Graph V
  even : Even (Fintype.card V)
  w : V → ℝ
  hw : Prob w
  uniform : ∀ i, w i = 1/(Fintype.card V : ℝ)
  β : ℝ
  attained : Has G w (1/2) β
  low : ∀ y, Exchange.Half w y → β ≤ Q G y
  vol : 1/50+η/30 ≤ β
  penal : 1/50-t ≤ β-η*Q G w ∧ β-η*Q G w ≤ 1/50
  K : ℕ
  k : ℕ
  kp : 0 < K
  meshSize : mesh K ≤ t
  least : ∀ m, 0 < m → mesh m ≤ t → K ≤ m
  size : 1 ≤ (k:ℝ)*t^2 ∧ ((k:ℝ)-1)*t^2 < 1
  u : ℝ
  root : 0 ≤ u ∧ u^2=t
  p : Fin k → ℝ
  law : Prob p
  weights : ∀ j, p j = 1/(k:ℝ)
  R : Fin k → V → Prop
  l : Fin k → ℝ
  marked : ∀ j, Exchange.Half w (cut (R j) w) ∧ 0 ≤ l j ∧ l j ≤ 1/2 ∧
    Q G (cut (R j) w) ≤ β+3*t ∧ linearGap G w (cut (R j) w) (l j) ≤ 2*u
  jointFloor : ∀ i j, G.adj i j → η/8 ≤ joint p (both R) (i,j)
  test : ∀ f : V → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
    (∀ i j, G.adj i j → f i*f j=0) →
    av p (fun s => l s/2-2*(β-η*Q G w)-η*Exchange.dot w f-
      max (l s-Exchange.dot (cut (R s) w) f) 0) ≤ 30*t
  missing : deficit (edge G w) (both R) η p ≤ 21*t
  marginal : let x := fun j i => if R j i then (1:ℝ) else 0
             av w (fun i => |row G w p x η i-2*(β-η*Q G w)-mark p x l i|) ≤ 91*t
  L : (V → ℝ) → ℝ
  selector : Upper G w L
  S : Type
  [fs : Fintype S]
  x : S → V → ℝ
  m : S → ℝ
  origins : ∀ s, (∃ j, x s = cut (R j) w ∧ m s=l j) ∨ (Corner G w (x s) ∧ m s=L (x s))
  listIn : ∀ j, ∃ s, x s = cut (R j) w ∧ m s=l j
  trueIn : ∀ y, Corner G w y → ∃ s, x s=y ∧ m s=L y

attribute [local instance] ListData.fv ListData.fs

def Target (d : ListData η t) := Pool d.G d.w (fun s => radius d.G (d.x s) (d.m s)) d.x d.K (η/24)

theorem impossible (d : ListData η t) (he : 0 < η) (ht : 0 < t)
    (ts : t ≤ 1) (tiny : t ≤ (η/200)^2) : ¬ Target d := by
  have a : d.u ≤ η/200 := by nlinarith [d.root.2]
  have b : t ≤ d.u := by nlinarith [d.root.1,d.root.2]
  have z (s) : Exchange.Half d.w (d.x s) ∧ (0 ≤ d.m s ∧ d.m s ≤ 1/2) ∧
      Q d.G (d.x s) ≤ d.β+3*t ∧ linearGap d.G d.w (d.x s) (d.m s) ≤ 2*d.u := by
    rcases d.origins s with ⟨j,x,m⟩|⟨h,m⟩
    · rw [x,m]
      obtain ⟨u,v,w,y,z⟩ := d.marked j
      exact ⟨u,⟨v,w⟩,y,z⟩
    rw [m]
    obtain ⟨hl,g⟩ := cornerMark d.hw d.selector h
    obtain ⟨y,n,w,r,q⟩ := d.attained
    have e := h.2.2 y ⟨fun i => ⟨n i,w i⟩,r⟩
    exact ⟨h.1,hl,by linarith,by linarith [d.root.1]⟩
  exact noPool d.hw d.kp d.meshSize he ht b d.root.2 a (fun s => (z s).1)
    (fun s => (z s).2.1) d.low (fun s => (z s).2.2.1) d.vol (fun s => (z s).2.2.2)

def IntegerBound (G : Graph V) :=
  ∃ U : Finset V, U.card = Fintype.card V / 2 ∧ edges G U ≤ Fintype.card V ^ 2 / 50

def Production := ∀ (V : Type) [Fintype V] (G : Graph V), ¬ IntegerBound G →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/4-1/25 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ → Nonempty (ListData η t)

def Construction := ∀ η : ℝ, 0 < η → η ≤ 1/4-1/25 → ∀ δ : ℝ, 0 < δ →
  ∃ t : ℝ, 0 < t ∧ t < δ ∧ ∀ d : ListData η t, Target d

theorem closure (produce : Production) (construct : Construction) (G : Graph V) : IntegerBound G := by
  by_contra h
  obtain ⟨η,e,u,δ,p,f⟩ := produce V G h
  obtain ⟨t,q,s,g⟩ := construct η e u (min δ (min 1 ((η/200)^2))) (by positivity)
  rw [lt_min_iff,lt_min_iff] at s
  obtain ⟨d⟩ := f t q s.1
  exact impossible d e q s.2.1.le s.2.2.le (g d)

end Joint
