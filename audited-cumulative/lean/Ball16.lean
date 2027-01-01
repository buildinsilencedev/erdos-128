import Charges15
noncomputable section
namespace AuditXVI
open Finset Classical AstraA AuditXV
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

theorem directedW11 (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y)
    (pos : 0<Q G S) (I K R z : V → ℝ) (ni : 0≤I) (ci : I≤S) (nk : 0≤K) (ck : K≤w-S)
    (i : Ind G I) (k : Ind G K) (dec : S=I+R+z)
    (whole : E G I z=M I*M z) (anti : E G K z=0) :
    M K-E G K R/(4*Q G S)+(M K-M I)^2≤M I*(1-4*M z)-4*E G I R := by
  have h := ball117a nw mw ns cs ms best pos I K ni ci nk ck i k
  have e : E G K (S-I)=E G K R := by
    rw [dec,add_assoc,add_sub_cancel_left,Esymm,Eadd,Esymm G R K,Esymm G z K,anti,add_zero]
  have f : E G I S=E G I R+M I*M z := by
    have g := Qind ni i
    unfold Q at g
    rw [dec,Esymm,Eadd,Eadd,Esymm G R I,Esymm G z I,whole]
    linarith
  rw [e,f] at h
  linarith
end AuditXVI
