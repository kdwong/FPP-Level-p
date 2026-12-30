import AlgebraicFPP.BottomLayerInertia
import AlgebraicFPP.MultiplicityFirstLevel

/-! The multiplicity inequalities for arbitrary compact presentations. -/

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
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  {Q : GKCoordinates B l} (L : Q.Presentation) (X : HC.{0} R.pair) (Z : HC.{0} L.pair)
  (τ : LeviCompactType B) (σ : CompactType A₀)
  (b : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ)
  (h : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)

local notation "E" => toLinearMapl (L.action τ.action) Z.obj.compactAction
local notation "F" => toLinearMapl (R.action σ.action) X.obj.compactAction
local notation "U" => isotypic (L.action τ.action) Z.obj.compactAction
local notation "V" => isotypic (R.action σ.action) X.obj.compactAction

/-- Equation (1) on the multiplicity spaces of the two indicated types,
with the ambient copies restricted to the specified subspace. -/
abbrev TypeMultiplicityInequalities (I : Submodule ℂ X.obj.V) : Prop :=
  MultiplicityInequalities (E) (F) b h I

/-- The isotypic inequalities after multiplication by the dimensions
of the two types, valid also for singular restricted forms. -/
theorem scaled_indices_of_type_multiplicities (I : Subrepresentation X.obj.compactAction)
    (c : TypeMultiplicityInequalities R L X Z τ σ b h I.toSubmodule) :
    σ.dim * (inertia b (U)).1 ≤ τ.dim * (inertia h (I.toSubmodule ⊓ V)).1 ∧
    σ.dim * (inertia b (U)).2 ≤ τ.dim * (inertia h (I.toSubmodule ⊓ V)).2 := by
  let : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  let : Nontrivial (Fin σ.dim → ℂ) := σ.simple.1
  let := finite_compact_copies (P := Q) L τ.action Z
  let := finite_compact_copies (P := P.pairCoordinates) R σ.action X
  let : Representation.IsSemisimpleRepresentation X.obj.compactAction :=
    X.obj.isGK.1.semisimple R.pair.reductive
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, hmn⟩ := c
  obtain ⟨hs, ht, hle, _⟩ := hmn m n hm hn
  have h' := (multiplicity_inequality_iff_scaled_isotypic hm hs hn ht I).mp hle
  simpa using h'

end ClassicalFPP.ABPTV
