import ClassicalFPP.SectionFourTrivialRelativeWallParabolic
import ClassicalFPP.SectionFourTrivialWallLeviBracket
import ClassicalFPP.SectionFourContentStagesRelativeData

noncomputable section

open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups Representation WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation:max "q" x:arg => lemma47OriginalSplitLeviProjection n x
local notation:max "B" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation:max "P₀" x:arg => lemma47SplitAmbientPair x
local notation:max "P" x:arg => lemma47SplitParabolicPair x
local notation:max "L" x:arg => lemma47SplitLeviPair x

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private local instance (a : Fin n → ℝ) : Module.Flat ℂ (B a) :=
  @Module.Flat.of_free ℂ (B a) _ _ _ (Module.Free.of_divisionRing ℂ (B a))

variable (x y : Fin n → ℝ) (φ : (B y) →ₐc[ℂ] (B x))
  (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (B x))

local notation "O" => coordinateRestrictedPair (L y) φ
local notation "D" => (p x).comap (l y).incl
local notation "wallIncl" => (l y).incl

local notation "inc" => lemma47SplitWallParabolicInclusion x y
local notation "Pᵣ" => lemma47SplitWallParabolicPair x y φ hφ hBx

include hφ hBx in
/-- The relative Levi projection is the restriction of the actual fine
Levi projection. It preserves the fine compact adjoint action. -/
theorem lemma47SplitWallLeviProjection_adjoint :
    (((q x).comp inc).toLinearMap.rTensor (B x)).comp (Pᵣ).adjoint.coact =
      (L x).adjoint.coact.comp ((q x).comp inc).toLinearMap := by
  apply LinearMap.ext
  intro X
  have hinc := LinearMap.congr_fun (lemma47SplitWallParabolicInclusion_adjoint x y φ hφ hBx) X
  have hproj := LinearMap.congr_fun (lemma47SplitParabolicProjection_adjoint x) (inc X)
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap] at hinc hproj
  simpa only [LieHom.toLinearMap_comp, LinearMap.comp_apply, LinearMap.rTensor_comp_apply,
    LieHom.coe_toLinearMap, hinc] using hproj

include hφ hBx in
theorem lemma47SplitWallLeviProjection_inclusion :
    ((q x).comp inc).comp (Pᵣ).inclusion = (L x).inclusion := by
  apply LieHom.ext
  intro T
  have hT : inc ((Pᵣ).inclusion T) =
      LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n x) ((L x).inclusion T) := by
    apply Subtype.ext
    exact splitWallLevi_tangent x y φ hφ T
  change (q x) (inc ((Pᵣ).inclusion T)) = _
  rw [hT, lemma47OriginalSplitLeviProjection_retraction]

include hφ hBx in
theorem lemma47SplitWallLevi_adjoint :
    ((wallIncl).toLinearMap.rTensor (B x)).comp (O).adjoint.coact =
      (P₀ x).adjoint.coact.comp (wallIncl).toLinearMap :=
  colinear_of_algebraicPoints hBx (wallIncl).toLinearMap (splitWallLevi_atPoint x y φ hφ)

include hφ hBx in
private theorem splitWallRestrictedLevi_preservesBracket :
    EnvelopingCoaction.PreservesBracket (O).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective
    (O).adjoint (P₀ x).adjoint (lemma47SplitAmbient_preservesBracket x)
    (wallIncl) Subtype.val_injective (lemma47SplitWallLevi_adjoint x y φ hφ hBx)

theorem splitAdjoint_differential_of_inclusion
    {M : Type} [LieRing M] [LieAlgebra ℂ M]
    (P₁ : PairCoordinates (B x) M) (f : M →ₗ⁅ℂ⁆ g) (hf : Function.Injective f)
    (ht : f.comp P₁.inclusion = (P₀ x).inclusion)
    (hc : (f.toLinearMap.rTensor (B x)).comp P₁.adjoint.coact =
      (P₀ x).adjoint.coact.comp f.toLinearMap)
    (T : AlgebraicGroupLieAlgebra ℂ (B x)) (v : M) :
    LinearMap.tensorComponent (tangentFunctional (B x) T) (P₁.adjoint.coact v) =
      ⁅P₁.inclusion T, v⁆ := by
  apply hf
  let _ := P₁.adjoint
  let _ := (P₀ x).adjoint
  let F : Hom ℂ (B x) M g := ⟨f.toLinearMap, hc⟩
  have hnatural := differential_natural T F v
  have hamb := (LinearMap.congr_fun ((lemma47SplitAdjointModule x).differential T) (f v)).symm
  have hincl := DFunLike.congr_fun ht T
  exact hnatural.symm.trans (hamb.trans
    ((congrArg (fun z : g ↦ ⁅z, f v⁆) hincl).symm.trans (f.map_lie _ _).symm))

include hφ hBx in
private theorem splitWallParabolic_adjoint_ambient :
    ((((wallIncl).comp (D).incl).toLinearMap.rTensor (B x)).comp (Pᵣ).adjoint.coact) =
      (P₀ x).adjoint.coact.comp ((wallIncl).comp (D).incl).toLinearMap := by
  apply LinearMap.ext
  intro X
  have hpar := LinearMap.congr_fun (lemma47SplitWallParabolicPair_adjoint x y φ hφ hBx) X
  have hlevi := LinearMap.congr_fun (lemma47SplitWallLevi_adjoint x y φ hφ hBx) ((D).incl X)
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap] at hpar hlevi
  simpa only [LieHom.toLinearMap_comp, LinearMap.comp_apply, LinearMap.rTensor_comp_apply,
    LieHom.coe_toLinearMap, hpar] using hlevi

include hφ hBx in
/-- Normalized induction at a wall uses the adjoint kernel of the fine
Levi projection inside the actual wall Levi and the same inducing
pair as the original fine flag. -/
def lemma47SplitWallRelativeData : RelativeNormalizedInductionData (L y) (L x) :=
  relativeDataOfProjection (L y) (L x) O (coordinatePairRestriction (L y) φ)
    D Pᵣ rfl (lemma47SplitWallParabolicPair_adjoint x y φ hφ hBx)
    ((q x).comp inc) (lemma47SplitWallLeviProjection_inclusion x y φ hφ hBx)
    (lemma47SplitWallLeviProjection_adjoint x y φ hφ hBx)
    (splitWallRestrictedLevi_preservesBracket x y φ hφ hBx)
    (EnvelopingCoaction.preservesBracket_of_injective (Pᵣ).adjoint (O).adjoint
      (splitWallRestrictedLevi_preservesBracket x y φ hφ hBx)
      (D).incl Subtype.val_injective (lemma47SplitWallParabolicPair_adjoint x y φ hφ hBx))
    (splitAdjoint_differential_of_inclusion x Pᵣ ((wallIncl).comp (D).incl)
      (Subtype.val_injective.comp Subtype.val_injective)
      (LieHom.ext fun T ↦ splitWallLevi_tangent x y φ hφ T)
      (splitWallParabolic_adjoint_ambient x y φ hφ hBx))
    (lemma47SplitWallLevi_preservesBracket x)
    (splitAdjoint_differential_of_inclusion x (L x) (l x).incl Subtype.val_injective
      (lemma47SplitLeviPair_inclusion x) (lemma47SplitLeviPair_adjoint x))

end ClassicalFPP.SectionFour
