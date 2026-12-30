import AlgebraicFPP.TypeMultiplicityInequalities
import AlgebraicFPP.ImageStability

/-! Weighted isotypic signatures in the selected simple quotient. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open Representation.IntertwiningMap (toLinearMapl)
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Abstract

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  {Q : GKCoordinates B l} (L : Q.Presentation) (X : HC.{0} R.pair) (Z : HC.{0} L.pair)
  (τ : LeviCompactType B) (σ : CompactType A₀)
  (b : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ)
  (h : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)

local notation "U" => isotypic (L.action τ.action) Z.obj.compactAction
local notation "V" => isotypic (R.action σ.action) X.obj.compactAction

/-- Both signs of the full isotypic inequality, with the compact type
dimensions crossed. The ambient form may be singular on the specified
intersection. -/
def ScaledIsotypicInequalities (I : Submodule ℂ X.obj.V) : Prop :=
  σ.dim * (inertia b (U)).1 ≤ τ.dim * (inertia h (I ⊓ V)).1 ∧
  σ.dim * (inertia b (U)).2 ≤ τ.dim * (inertia h (I ⊓ V)).2

/-- Equation (1) implies the two scaled inequalities on any stable layer. -/
theorem scaled_isotypic_of_multiplicity_inequalities (I : Subrepresentation X.obj.compactAction) :
    TypeMultiplicityInequalities R L X Z τ σ b h I.toSubmodule →
      ScaledIsotypicInequalities R L X Z τ σ b h I.toSubmodule :=
  scaled_indices_of_type_multiplicities (P := P) (Q := Q) R L X Z τ σ b h I

/-- Let a compact map into a module be given, and let its image
be carried to a chosen subquotient. For either bottom-layer map,
the two multiplicity inequalities imply the scaled inequalities on
the intersection of this image with the ambient isotypic subspace. -/
theorem scaled_isotypic_on_layer_image
    {D : Type} [AddCommGroup D] [Module ℂ D] (ρ : Representation ℂ R.K D)
    {M N : GK.{0} R.pair} (f : D →ₗ[ℂ] M.V)
    (hf : ∀ g u, f (ρ g u) = M.compactAction g (f u))
    (k : N ⟶ M) (p : N ⟶ X.obj) :
    let I := ((LinearMap.range f).comap (GK.linear k)).map (GK.linear p)
    TypeMultiplicityInequalities R L X Z τ σ b h I →
      ScaledIsotypicInequalities R L X Z τ σ b h I := by
  intro I
  let S : Subrepresentation X.obj.compactAction := {
    toSubmodule := I
    apply_mem_toSubmodule := stable_layer_image ρ N.compactAction M.compactAction
      X.obj.compactAction f (GK.linear k) (GK.linear p) hf (GK.group k) (GK.group p) }
  exact scaled_isotypic_of_multiplicity_inequalities (P := P) (Q := Q) R L X Z τ σ b h S

end Abstract

end ClassicalFPP.ABPTV
