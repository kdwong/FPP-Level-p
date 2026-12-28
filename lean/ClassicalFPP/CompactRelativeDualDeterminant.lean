import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.CompactDeterminantContraction
import ClassicalFPP.PairFiniteDual
import ClassicalFPP.RelativeProjectedBoundary

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "W" => g ⧸ H.toSubmodule
local notation "m" => Module.finrank ℂ (W)
local notation "Det" => Module.Dual ℂ (⋀[ℂ]^(m) (W))
local notation "c" => quotientAdjointComodule H P Q hi hB

/-- If the tangent action on the quotient has zero trace, the dual determinant line
with its rational compact coaction extends to the larger pair with zero Lie algebra action. -/
abbrev compactRelativeDualDeterminant
    (htrace : ∀ x : H, LinearMap.trace ℂ (W) (quotientAdjointLieHom H x) = 0) :
    Representations.{u} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ (Det)) (0)
    (exteriorPowerDualComodule (c) hB (m)) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      let E := relativeExteriorGKModule H P Q hP hi hB hinc hder (m)
      let _ : FiniteDimensional ℂ E.V :=
        Module.Finite.of_basis ((Module.finBasis ℂ (W)).exteriorPower (m))
      let E' := Representations.finiteDualModule hB E
      have hz : E'.action (Q.inclusion D) = 0 := by
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro w
        refine (Representations.finiteDualModule_action_apply hB E (Q.inclusion D) f w).trans ?_
        let z : ⋀[ℂ]^(m) (W) := w
        let α : Det := f
        have he : exteriorAction (quotientAdjointLieHom H (Q.inclusion D)) (m) z = 0 :=
          (topExteriorAction_eq_trace (quotientAdjointLieHom H (Q.inclusion D)) z).trans
            ((congrArg (fun t : ℂ ↦ t • z) (htrace (Q.inclusion D))).trans (zero_smul ℂ z))
        change -α (exteriorAction (quotientAdjointLieHom H (Q.inclusion D)) (m) z) = 0
        exact (congrArg (fun t ↦ -α t) he).trans (by simp)
      have e₁ : E'.coaction = finiteDual E.coaction hB :=
        (inferInstance : Q.Presentation).action_injective (Representations.action_coaction E')
      have e₂ : E.coaction = exteriorPowerComodule (c) (m) :=
        (inferInstance : Q.Presentation).action_injective (Representations.action_coaction E)
      have hd := E'.differential D
      rw [e₁, e₂] at hd
      exact hz.symm.trans hd
    · exact ⟨0, by
      apply TensorProduct.ext'
      intro x f
      rfl⟩

variable (Y : Representations.{u} P)
  (htrace : ∀ x : H, LinearMap.trace ℂ (g ⧸ H.toSubmodule) (quotientAdjointLieHom H x) = 0)

local notation "Yt" => Representations.tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) Y hB

private abbrev bracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap

/-- For a trace-free projected bracket, the actual tensor coefficient action is the
dual-determinant action in the complementary exterior differential. -/
theorem compactRelativeDualDeterminant_projectedAction
    (s : (W) →ₗ[ℂ] g)
    (hs : ∀ a, LinearMap.trace ℂ (W) (projectedBracket H.toSubmodule.mkQ s bracket a) = 0)
    (a : W) (ω : Det) (v : Y.V) :
    ((Yt).action.toLinearMap.comp s) a (ω ⊗ₜ[ℂ] v) =
      ω ⊗ₜ[ℂ] ((Y.action.toLinearMap.comp s -
        determinantCoefficientAction (E := Y.V) (projectedBracket H.toSubmodule.mkQ s bracket)) a v) := by
  let L := compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace
  have h := Representations.tensorProduct_action_tmul L Y hB (s a) (show L.V from ω) v
  refine h.trans ?_
  change (0 : Det) ⊗ₜ[ℂ] v + ω ⊗ₜ[ℂ] Y.action (s a) v = _
  have hz : determinantCoefficientAction (E := Y.V) (projectedBracket H.toSubmodule.mkQ s bracket) a = 0 := by
    simp only [determinantCoefficientAction, LinearMap.comp_apply, hs, map_zero]
  simp only [LinearMap.sub_apply, hz, sub_zero, TensorProduct.zero_tmul, zero_add, LinearMap.comp_apply]
  rfl

end ClassicalFPP.LieCochain
