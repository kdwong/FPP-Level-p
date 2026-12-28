import ClassicalFPP.CompactLeviDeterminant
import ClassicalFPP.CompactRelativeDualDeterminant

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
  ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (hB : AlgebraicPointsSeparate B)

set_option maxHeartbeats 600000 in
private def trivialLineTensorIso (D Y : Representations.{u} P) (ε : D.V ≃ₗ[ℂ] ℂ)
    (hLie : ∀ x, D.action x = 0)
    (hD : ∀ (p : B →ₐ[ℂ] ℂ) ω, atPoint p D.coaction ω = ω) :
    tensorProduct D Y hB ≅ Y := by
  let Yt := Representations.tensorProduct D Y hB
  let α : Yt.V ≃ₗ[ℂ] Y.V :=
    (TensorProduct.congr ε (LinearEquiv.refl ℂ Y.V)).trans (TensorProduct.lid ℂ Y.V)
  have hα (ω : D.V) (v : Y.V) : α (ω ⊗ₜ[ℂ] v) = ε ω • v := by
    change TensorProduct.lid ℂ Y.V (TensorProduct.congr ε (LinearEquiv.refl ℂ Y.V)
      (ω ⊗ₜ[ℂ] v)) = ε ω • v
    rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, LinearEquiv.refl_apply]
  refine Representations.isoOfLinearEquiv α ⟨?_, ?_⟩
  · intro x v
    have h : α.toLinearMap.comp (Yt.action x) = (Y.action x).comp α.toLinearMap := by
      apply TensorProduct.ext'
      intro ω y
      change α ((Representations.tensorProduct D Y hB).action x (ω ⊗ₜ[ℂ] y)) =
        Y.action x (α (ω ⊗ₜ[ℂ] y))
      rw [Representations.tensorProduct_action_tmul]
      rw [hLie, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, hα, hα, map_smul]
    exact LinearMap.congr_fun h v
  · symm
    apply colinear_of_algebraicPoints hB
    intro p v
    have h : α.toLinearMap.comp (atPoint p Yt.coaction) =
        (atPoint p Y.coaction).comp α.toLinearMap := by
      apply TensorProduct.ext'
      intro ω y
      change α (atPoint p Yt.coaction (ω ⊗ₜ[ℂ] y)) = atPoint p Y.coaction (α (ω ⊗ₜ[ℂ] y))
      rw [tensorProduct_coaction]
      erw [atPoint_tensor p D.coaction Y.coaction, hD, hα, hα, map_smul]
    exact LinearMap.congr_fun h v


private theorem trivialLineTensorIso_hom_tmul (D Y : Representations.{u} P) (ε : D.V ≃ₗ[ℂ] ℂ)
    (hLie : ∀ x, D.action x = 0)
    (hD : ∀ (p : B →ₐ[ℂ] ℂ) ω, atPoint p D.coaction ω = ω)
    (ω : D.V) (v : Y.V) :
    linearMap (trivialLineTensorIso hB D Y ε hLie hD).hom (ω ⊗ₜ[ℂ] v) = ε ω • v := by
  change TensorProduct.lid ℂ Y.V
    (TensorProduct.congr ε (LinearEquiv.refl ℂ Y.V) (ω ⊗ₜ[ℂ] v)) = ε ω • v
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, LinearEquiv.refl_apply]

private theorem trivialPoint (D : Representations.{u} P) (d : TauCeti.Comodule ℂ B D.V)
    (hd : D.coaction = d) (hc : ∀ v : D.V, d.coact v = v ⊗ₜ[ℂ] (1 : B))
    (p : B →ₐ[ℂ] ℂ) (v : D.V) : atPoint p D.coaction v = v := by
  change LinearMap.tensorComponent p.toLinearMap (D.coaction.coact v) = v
  rw [hd, hc, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "H" => Q.compactLeviTangent hC
local notation "Pm" => Q.compactLieAtLeviGroup hC
local notation "Qm" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (H)
local notation "topDegree" => Module.finrank ℂ (W)

local notation "Line[" h "]" => compactRelativeDualDeterminant (H) (Pm) (Qm) hP hi hB hinc hder h

private theorem compactLeviDeterminant_atPoint
    (htrace : ∀ x : (H), LinearMap.trace ℂ (W) (quotientAdjointLieHom (H) x) = 0)
    (p : B →ₐ[ℂ] ℂ) (ω : (Line[htrace]).V) :
    atPoint p (Line[htrace]).coaction ω = ω := by
  let c := quotientAdjointComodule (H) (Pm) (Qm) hi hB
  let d := exteriorPowerDualComodule c hB (topDegree)
  have he : (Line[htrace]).coaction = d :=
    (inferInstance : (Pm).Presentation).action_injective
      (Representations.action_coaction (Line[htrace]))
  exact Representations.trivialPoint (Line[htrace]) d he
    (Q.compactLevi_quotient_topDual_coact hC hB) p ω

/-- A scalar identification of the dual determinant line removes the compact
determinant twist by an isomorphism of algebraic joint modules. -/
def compactLeviDeterminantUntwist
    (htrace : ∀ x : (H), LinearMap.trace ℂ (W) (quotientAdjointLieHom (H) x) = 0)
    (Y : Representations.{u} (Pm))
    (ε : Module.Dual ℂ (⋀[ℂ]^(topDegree) (W)) ≃ₗ[ℂ] ℂ) :
    Representations.tensorProduct (Line[htrace]) Y hB ≅ Y :=
  Representations.trivialLineTensorIso hB (Line[htrace]) Y ε (fun _ ↦ rfl)
    (Q.compactLeviDeterminant_atPoint hC hB htrace)

set_option maxHeartbeats 600000 in
/-- The untwisting morphism is scalar evaluation on elementary tensors. -/
theorem compactLeviDeterminantUntwist_hom_tmul
    (htrace : ∀ x : (H), LinearMap.trace ℂ (W) (quotientAdjointLieHom (H) x) = 0)
    (Y : Representations.{u} (Pm))
    (ε : Module.Dual ℂ (⋀[ℂ]^(topDegree) (W)) ≃ₗ[ℂ] ℂ)
    (ω : Module.Dual ℂ (⋀[ℂ]^(topDegree) (W))) (v : Y.V) :
    Representations.linearMap (Q.compactLeviDeterminantUntwist hC hB htrace Y ε).hom
      (ω ⊗ₜ[ℂ] v) = ε ω • v := by
  exact Representations.trivialLineTensorIso_hom_tmul hB (Line[htrace]) Y ε (fun _ ↦ rfl)
    (Q.compactLeviDeterminant_atPoint hC hB htrace) ω v

end ClassicalFPP.ProperThetaStableParabolic
