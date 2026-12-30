import ClassicalFPP.PairedCentralizerCut

/-! Restriction to a single nonzero eigenspace in an orthogonal grading. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [Fintype I] [DecidableEq I]
  {o : J → J} {s : Set J} {d : J → ℂ} {a : ℂ} {j : I → J}
local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)

/-- A labelling of one member of a pair of opposite eigenspaces.
The support consists of both members. -/
structure PairedLevel (o : J → J) (s : Set J) (d : J → ℂ) (a : ℂ) (j : I → J) : Prop where
  involutive : Function.Involutive o
  odd : ∀ k, d (o k) = -d k
  nonzero : a ≠ 0
  injective : Function.Injective j
  image : ∀ k, k ∈ Set.range j ↔ d k = a
  support : ∀ k, k ∈ s ↔ d k = a ∨ d k = -a

namespace PairedLevel
variable (E : PairedLevel o s d a j)
local notation "R" => orthogonalPairingRootVector o (PairedLevel.involutive E)

include E

theorem eigen (i : I) : d (j i) = a := (E.image _).mp (Set.mem_range_self i)

theorem disjoint (i k : I) : j i ≠ o (j k) := by
  intro h
  have he := congrArg d h
  rw [E.eigen,E.odd,E.eigen] at he
  exact E.nonzero ((mul_eq_zero.mp (show (2:ℂ) * a = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left (by norm_num))

theorem submatrix_mul {X : Matrix J J ℂ} (h : ⁅X,diagonal d⁆ = 0)
    (Y : Matrix J J ℂ) :
    (X*Y).submatrix j j = X.submatrix j j * Y.submatrix j j := by
  ext b c
  simp only [submatrix_apply,Matrix.mul_apply]
  calc
    _ = ∑ k ∈ Finset.univ.image j, X (j b) k * Y k (j c) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hz : X (j b) k = 0 := by
        by_contra hne
        have he := (commute_diagonal_iff _ _).mp h _ _ hne
        obtain ⟨i,rfl⟩ := (E.image k).mpr (he.symm.trans (E.eigen b))
        exact hk (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [hz,zero_mul]
    _ = _ := Finset.sum_image (f := fun k ↦ X (j b) k * Y k (j c)) E.injective.injOn

/-- Skew-adjointness determines the action on the opposite eigenspace. -/
theorem vanishing (X : L₀) (hs : Supported s X.val) (hc : ⁅X.val,diagonal d⁆ = 0)
    (hz : X.val.submatrix j j = 0) : X = 0 := by
  apply Subtype.ext
  ext b c
  change X.val b c = 0
  by_contra hn
  have he := (commute_diagonal_iff _ _).mp hc b c hn
  have hzero (u v : J) (hu : d u = a) (hv : d v = a) : X.val u v = 0 := by
    obtain ⟨i,rfl⟩ := (E.image u).mpr hu
    obtain ⟨k,rfl⟩ := (E.image v).mpr hv
    exact congrArg (fun Y : Matrix I I ℂ ↦ Y i k) hz
  rcases (E.support b).mp (hs _ _ hn).1 with h|h
  · exact hn (hzero b c h (he.symm.trans h))
  have hv := hzero (o c) (o b) (by rw [E.odd,← he,h,neg_neg]) (by rw [E.odd,h,neg_neg])
  have hx := (mem_orthogonalPairingLieAlgebra_iff o E.involutive _).mp X.property b c
  rw [hv] at hx
  exact hn (by simpa using hx.symm)

end PairedLevel

end ClassicalFPP.CompactFactor
