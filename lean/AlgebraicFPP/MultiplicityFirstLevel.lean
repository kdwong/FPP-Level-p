import AlgebraicFPP.SignatureTransfer
import AlgebraicFPP.HCFirstLevel

/-! Equation (1) and Definition 2.1 on the given Harish-Chandra module. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation) (D : CompactWeightData P)
  {Q : GKCoordinates B l} (L : Q.Presentation) (X : HC.{0} R.pair) (Z : HC.{0} L.pair)
  {b : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ}
  {H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ}
  {I : Submodule ℂ X.obj.V}

local notation "E[" τ "]" => toLinearMapl (L.action (τ).action) Z.obj.compactAction
local notation "F[" σ "]" => toLinearMapl (R.action (σ).action) X.obj.compactAction
local notation "U[" τ "]" => isotypic (L.action (τ).action) Z.obj.compactAction
local notation "W[" σ "]" => isotypic (R.action (σ).action) X.obj.compactAction

/-- Positive and negative vectors in two inducing types give
indefiniteness on the first noncompact level whenever their matched
types are a lowest type and a neighbor, respectively. Both vectors
belong to the image of the same bottom layer. -/
theorem firstLevel_indefinite_of_multiplicity_inequalities
    (τ τ' : LeviCompactType B) (δ σ : CompactType A₀)
    (hl : D.IsLowestJoint R X.obj.toJointRepresentation δ)
    (hn : σ = δ ∨ Neighbor R D δ σ)
    (c : MultiplicityInequalities (E[τ]) (F[δ]) b H I)
    (c' : MultiplicityInequalities (E[τ']) (F[σ]) b H I)
    (hp : ∃ v ∈ U[τ], 0 < (b v v).re)
    (hm : ∃ v ∈ U[τ'], (b v v).re < 0) :
    IndefiniteOn H (I ⊓ firstLevel R D X) ∧ IndefiniteOn H (firstLevel R D X) := by
  let : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  let : Nontrivial (Fin τ'.dim → ℂ) := τ'.simple.1
  let : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  let : Nontrivial (Fin σ.dim → ℂ) := σ.simple.1
  let := finite_compact_copies (P := Q) L τ.action Z
  let := finite_compact_copies (P := Q) L τ'.action Z
  obtain ⟨v, hv, hv'⟩ := c.positive_in_layer hp
  obtain ⟨w, hw, hw'⟩ := c'.negative_in_layer hm
  have hd : W[δ] ≤ firstLevel R D X :=
    le_iSup_of_le δ (le_iSup_of_le ⟨δ, hl, Or.inl rfl⟩ le_rfl)
  have hs : W[σ] ≤ firstLevel R D X :=
    le_iSup_of_le σ (le_iSup_of_le ⟨δ, hl, hn⟩ le_rfl)
  exact ⟨⟨v, ⟨hv.1, hd hv.2⟩, w, ⟨hw.1, hs hw.2⟩, hv', hw'⟩,
    ⟨v, hd hv.2, w, hs hw.2, hv', hw'⟩⟩

/-- Under Hypothesis 2.2 every matched inducing isotypic component
whose bottom layer lies in the first level has nonnegative form.
Only the negative inequality of (1) enters this implication. -/
theorem nonnegative_of_firstLevel_transfer (τ : LeviCompactType B) (σ : CompactType A₀)
    (c : MultiplicityInequalities (E[τ]) (F[σ]) b H I)
    (htrans : I ⊓ W[σ] ≤ firstLevel R D X)
    (hpos : ∀ v ∈ firstLevel R D X, v ≠ 0 → 0 < (H v v).re) :
    ∀ w ∈ U[τ], 0 ≤ (b w w).re := by
  let : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  let : Nontrivial (Fin σ.dim → ℂ) := σ.simple.1
  let := finite_compact_copies (P := Q) L τ.action Z
  exact c.nonnegative_of_positive_layer (fun z hz ↦ hpos z (htrans hz))

end ClassicalFPP.ABPTV
