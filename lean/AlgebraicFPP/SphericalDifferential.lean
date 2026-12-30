import AlgebraicFPP.SphericalTransition

/-! Differentiation of the spherical vector. The central shift in the
half-sum of the positive roots disappears after projection. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine
open Descent

variable {n : ℕ} {d : ℝ}
local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

/-- The traceless part of the exponent plus the half-sum of the
positive restricted roots of common multiplicity $d$. -/
def sphericalWeight (d : ℝ) (ν : I → ℝ) (σ : S) : Diagonal n :=
  project n (fun j ↦ ν (σ j) - d * j.val)

theorem sphericalWeight_exchange (d : ℝ) (ν : I → ℝ) (σ : S) (i : Fin n) :
    sphericalWeight d ν (exchange σ i) - sphericalWeight d ν σ =
      (ν (σ i.succ) - ν (σ i.castSucc)) • coroot i := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  let y := (ν (σ i.succ) - ν (σ i.castSucc)) • coroot i
  have hy : project n y.val = y := by
    have hs : ∑ j, y.val j = 0 := y.property
    apply Subtype.ext
    funext j
    simp [project,hs]
  unfold sphericalWeight
  rw [← map_sub,← show project n y.val =
    (ν (σ i.succ) - ν (σ i.castSucc)) • coroot i from hy]
  apply congrArg (project n)
  funext j
  rcases eq_or_ne j i.castSucc with rfl | hj
  · simp [y,coroot,exchange,adjacent,hne]
    <;> ring
  rcases eq_or_ne j i.succ with rfl | hk
  · simp [y,coroot,exchange,adjacent,hne.symm]
    <;> ring
  simp [y,coroot,exchange,adjacent,hj,hk,Equiv.swap_apply_of_ne_of_ne hj hk]

theorem sphericalWeight_gap (d : ℝ) (ν : I → ℝ) (σ : S) (i : Fin n) :
    (sphericalWeight d ν (exchange σ i)).val i.castSucc -
      (sphericalWeight d ν (exchange σ i)).val i.succ =
      d + (ν (σ i.succ) - ν (σ i.castSucc)) := by
  simp [sphericalWeight,project,exchange,adjacent]
  <;> ring

/-- A normalized intertwiner which intertwines the derivatives of the
spherical vectors and fixes the invariant hyperplane has the prescribed
action on every traceless diagonal, including at singular parameters. -/
theorem spherical_transition_of_derivative {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hd : 0 < d) (ν : I → ℝ) (hν : Antitone ν) (σ : S) (i : Fin n) (hi : Falls σ i)
    (f g : Diagonal n →ₗ[ℝ] V)
    (hfix : ∀ y : Diagonal n, y.val i.castSucc = y.val i.succ → f y = g y)
    (hder : f (sphericalWeight d ν (exchange σ i)) = g (sphericalWeight d ν σ))
    (v : Diagonal n) :
    f v = g ((SphericalOperators.canonical n hd).simple i
      (ν (σ i.succ) - ν (σ i.castSucc)) v) := by
  apply spherical_transition hd (sub_nonneg.mpr (hν hi.le)) i f g hfix
  let z := sphericalWeight d ν (exchange σ i)
  let z' := sphericalWeight d ν σ
  let x := ν (σ i.succ) - ν (σ i.castSucc)
  have he : z - z' = x • coroot i := sphericalWeight_exchange d ν σ i
  have hc : z.val i.castSucc - z.val i.succ = d+x := sphericalWeight_gap d ν σ i
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  let w := (2 : ℝ) • z - (d+x) • coroot i
  have hw : w.val i.castSucc = w.val i.succ := by
    simp [w,coroot,hne,hne.symm]
    <;> linarith
  have hw' : w = (2 : ℝ) • z' - (d-x) • coroot i := by
    change (2 : ℝ) • z - (d+x) • coroot i = _
    rw [sub_eq_iff_eq_add.mp he,smul_add,two_smul ℝ (x • coroot i),
      add_smul d x (coroot i),sub_smul d x (coroot i)]
    abel
  have h := hfix w hw
  change f z = g z' at hder
  calc
    f ((d+x) • coroot i) = (2 : ℝ) • f z - f w := by
      rw [← map_smul,← map_sub,show (2 : ℝ) • z - w = (d+x) • coroot i by
        exact sub_sub_cancel _ _]
    _ = (2 : ℝ) • g z' - g w := by rw [hder,h]
    _ = g ((d-x) • coroot i) := by rw [hw',map_sub,map_smul,sub_sub_cancel]

end ClassicalFPP.SectionNine
