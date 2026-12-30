import AlgebraicFPP.CharacterNeighborMap
import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.RationalCompactGKModule

/-! Differentiation of the character-twisted compact action on a neighboring type. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule TauCeti.Comodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g}
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g)] {τ : CompactType A}
  (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (f : (Fin τ.dim → ℂ) →ₗ[ℂ] (ℂ ⊗[ℝ] g))
  (hf : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    f (atPoint p τ.action v) = p (η : ℂ ⊗[ℝ] A) • atPoint p P.adjoint (f v))
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔤" => ℂ ⊗[ℝ] g

include hA hf in
theorem character_neighbor_differential (Y : P.k) (v : Fin τ.dim → ℂ) :
    f (P.compactRationalAction τ.action Y v) =
      ⁅Y.val,f v⁆ + tangentFunctional (A₁) (P.compactTangentEquiv Y) (η:A₁) • f v := by
  letI := τ.action
  letI := P.adjoint
  let t := tangentFunctional (A₁) (P.compactTangentEquiv Y)
  have ha : coactComponent t (f v) = ⁅Y.val,f v⁆ := by
    rw [← P.compactTangentEquiv_inclusion Y]
    exact P.adjoint_differential (P.compactTangentEquiv Y) (f v)
  have hd := differential_twist (V := 𝔤) η (P.compactTangentEquiv Y) (f v)
  let c := twist (V := 𝔤) η
  have h := colinear_of_algebraicPoints hA (c := τ.action) (d := c) f
    (fun p w ↦ (hf p w).trans (twist_atPoint η P.adjoint p (f w)).symm)
  have he : c.coact (f v) = f.rTensor (A₁) (τ.action.coact v) := (LinearMap.congr_fun h v).symm
  have hl : LinearMap.tensorComponent t (c.coact (f v)) =
      f (P.compactRationalAction τ.action Y v) := by
    rw [he]
    exact LinearMap.tensorComponent_map t f LinearMap.id (τ.action.coact v)
  exact hl.symm.trans (hd.trans (congrArg (· + t (η:A₁) • f v) ha))

end ClassicalFPP.ABPTV
