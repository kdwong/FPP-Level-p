import AlgebraicFPP.Symplectic.LowestInCoordinates
import AlgebraicFPP.Symplectic.LeviTensorLinearMap
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourSelectedZeroFactor
import ClassicalFPP.SectionFourZeroPrincipalData
import ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
import ClassicalFPP.SectionFourZeroFactorParameterCoordinates
import ClassicalFPP.SectionFourZeroFactorCharacter
import ClassicalFPP.SectionFourZeroFactorInclusion

/-! Actual principal-series parameters of the selected zero-content factor. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification
private abbrev selectedZeroFullParameterSpace (m : ℕ) :=
  Module.Dual ℂ (originalNativeFullCartan m)

private theorem principal_of_prescribed_weight
    (r : ℕ) (h41 : (originalZeroFinePrincipalData r).Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (ν₀ : Fin r → ℤ) (hν₀ : Antitone ν₀) (hz : IsCompactParameter ν₀ 0)
    (ψ : selectedZeroFullParameterSpace r) (coords : Fin r → ℂ)
    (hcoord : ∀ j, (originalNativeFullWeightBasis r).repr ψ j = coords j)
    (hreal : ∀ j, (coords j).im = 0)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction
      ((originalLowestPositiveCartan r ν₀ hν₀).centralCharacter ψ))
    (hlow : ∃ δ₀ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest
        (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ₀ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ₀
        (originalNativeCompactWeight r (fun j ↦ (ν₀ j : ℂ)))) :
    ∃ δ₀ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ₀ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ₀
        (originalNativeCompactWeight r (fun j ↦ (ν₀ j : ℂ))) ∧
      ∃ (γ : Representations.{0} (zeroSignCartanPair r)) (ν : Module.Dual ℂ (Fin r → ℂ)),
        OrdinaryInduction.IsFineAt γ 0 ∧ Module.finrank ℂ γ.V = 1 ∧
        (originalZeroFinePrincipalData r).FineOccurs γ δ₀ ∧
        Representations.IsSubquotient Y.obj
          ((originalZeroFinePrincipalData r).principal γ ν) ∧
        (∀ j, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).im = 0) ∧
        Finset.univ.val.map (fun j : Fin r ↦ |(coords j).re|) =
          Finset.univ.val.map (fun j ↦
            |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).re|) := by
  refine hlow.elim fun δ₀ hw ↦ ?_
  have hr (j : Fin r) : ((originalNativeFullWeightBasis r).repr ψ j).im = 0 :=
    (congrArg Complex.im (hcoord j)).trans (hreal j)
  have h := originalZero_exists_actual_principal_parameter r h41 Y ν₀ hν₀ δ₀ hY hw.1 hw.2
    hz ψ hψ hr
  have he : Finset.univ.val.map (fun j : Fin r ↦ |(coords j).re|) =
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) ψ := by
    unfold coordinateAbsoluteRealSpectrum
    apply Multiset.map_congr rfl
    intro j _
    exact congrArg (fun z : ℂ ↦ |z.re|) (hcoord j).symm
  refine ⟨δ₀, hw.1, hw.2, ?_⟩
  rw [he]
  exact h

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)

  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
  (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
  (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "Cfine" => originalContentBottomLayerCartan n μ hμ hc
local notation "Qfine" => originalContentParabolic n μ hμ hc
local notation "I₀" => (show ABPTV.BottomLayerInput (Cfine) X from
  originalContentBottomLayerInput n μ hμ hc X δ hX hlow hweight)
local notation "Zfine" => ABPTV.BottomLayerInput.selectedLevi (C := (Cfine)) (X := X) (I₀) h23
local notation "c" => signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "c₂" => c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
local notation "hc₂" => zeroContentProductAxes_zero_grading c
local notation "μ₀" => zeroContentFibreWeight μ
local notation "b" => originalNativeFullWeightBasis n
local notation "Ψ" => @Add.add (selectedZeroFullParameterSpace n) inferInstance
  (Zfine).parameter (Qfine).rhoU

variable (S : OriginalContentSelectedZeroFactors n μ hμ hc
    (originalContentBottomLayerCartan n μ hμ hc) X
    (show ABPTV.BottomLayerInput (originalContentBottomLayerCartan n μ hμ hc) X from
      originalContentBottomLayerInput n μ hμ hc X δ hX hlow hweight) h23)
  (Λ : selectedZeroFullParameterSpace n)
  (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
  (hΛ : ∀ i : Fin n, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)

local notation "Y₀" => zeroGradeObject (c₂) (hc₂) S.W S.W_harishChandra

private theorem exchanged_right_action
    {V W Z G H L : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [LieRing G] [LieAlgebra ℂ G] [LieRing H] [LieAlgebra ℂ H]
    [LieRing L] [LieAlgebra ℂ L]
    (E : W ⊗[ℂ] V →ₗ[ℂ] Z)
    {d₀ : G →ₗ⁅ℂ⁆ Module.End ℂ V} {d : H →ₗ⁅ℂ⁆ Module.End ℂ V}
    {i : G →ₗ⁅ℂ⁆ H} (hd : d₀ = d.comp i) (D : L →ₗ⁅ℂ⁆ Module.End ℂ Z)
    (j : H → L) (k : G → L) (hk : ∀ x, k x = j (i x))
    (hE : ∀ y w v, E (w ⊗ₜ[ℂ] d y v) = D (j y) (E (w ⊗ₜ[ℂ] v))) :
    let T := E.comp (TensorProduct.comm ℂ V W).toLinearMap
    ∀ x v w, T (d₀ x v ⊗ₜ[ℂ] w) = D (k x) (T (v ⊗ₜ[ℂ] w)) := by
  intro T x v w
  have hm (u : V) : T (u ⊗ₜ[ℂ] w) = E (w ⊗ₜ[ℂ] u) := by
    exact congrArg E (TensorProduct.comm_tmul (R := ℂ) (M := V) (N := W) u w)
  rw [hm, hm, hd, hk]
  exact hE (i x) w v

open ClassicalFPP.RationalComodule

section LieTransport

variable {A B g₁ g₂ : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] {U : GKCoordinates A g₁} [U.Presentation]
  {W : GKCoordinates B g₂} [R : W.Presentation]
  {φ : A →ₐc[ℂ] B} {j : g₂ →ₗ⁅ℂ⁆ g₁}
  {hi : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
    j (W.inclusion D) = U.inclusion (coordinateTangentMap φ D)}
  {ha : ∀ (k : B →ₐ[ℂ] ℂ) (z : g₂),
    j (atPoint k W.adjoint z) = atPoint (k.comp φ.toAlgHom) U.adjoint (j z)}
  {hp : AlgebraicPointsSeparate B} {Z : Representations.{0} U}

variable {ht : (pairCoordinateTransport U W φ j hi ha hp Z).IsHarishChandra}


private theorem character_of_lie_transport
    (e : TransportedAction.Lie U W φ j hi ha hp Z ht)
    {ξ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g₂) →ₐ[ℂ] ℂ}
    (h : HasInfinitesimalCharacter (Z.action.comp j) ξ) :
    let T := pairCoordinateTransport U W φ j hi ha hp Z
    HasInfinitesimalCharacter (⟨T, T.isHC_iff.mpr ht⟩ : HC.{0} R.pair).obj.lieAction ξ := by
  unfold TransportedAction.Lie at e
  exact (congrArg (fun d ↦ HasInfinitesimalCharacter d ξ) e).mpr h

end LieTransport

set_option maxHeartbeats 1700000 in
private theorem selected_zero_central_character :
    HasInfinitesimalCharacter (S.W.action.comp (zeroGradeLieEquiv (c₂) (hc₂)).toLieHom)
      ((originalLowestPositiveCartan r (μ₀) (zeroContentFibreWeight_antitone μ hμ)).centralCharacter
        (zeroFactorFullParameter c (Zfine).parameter)) := by
  let T : S.W.V ⊗[ℂ] S.Y.V →ₗ[ℂ] (Zfine).inducing.V :=
    S.tensorLinearMap.comp (TensorProduct.comm ℂ S.W.V S.Y.V).toLinearMap
  have hT : Function.Injective T :=
    S.tensorLinearMap_bijective.1.comp (TensorProduct.comm ℂ S.W.V S.Y.V).injective
  have hLie := exchanged_right_action (V := S.W.V) (W := S.Y.V)
    (Z := (Zfine).inducing.V) S.tensorLinearMap
    (d := S.W.action) (i := (zeroGradeLieEquiv (c₂) (hc₂)).toLieHom)
    (d₀ := S.W.action.comp (zeroGradeLieEquiv (c₂) (hc₂)).toLieHom) rfl
    (Zfine).inducing.action (fun y ↦ contentLeviProductLieJoin c (zeroContentProductAxes c) (0,y))
    (fun x ↦ zeroFactorProductLieEquiv c (x,0)) (zeroFactorProductLieEquiv_right c)
    S.tensorLinearMap_right
  letI : Nontrivial S.Y.V := S.Y_irreducible.1
  obtain ⟨w, hw⟩ := exists_ne (0 : S.Y.V)
  exact originalContent_zeroFactor_hasInfinitesimalCharacter n μ hμ hc
      (Zfine).inducing (Zfine).parameter (Zfine).character
      (V := S.W.V) (W := S.Y.V) (S.W.action.comp (zeroGradeLieEquiv (c₂) (hc₂)).toLieHom) T hT hLie w hw

set_option allowUnsafeReducibility true in
attribute [local reducible] zeroGradeModule

private theorem zero_character_on_object {u : ℕ} (a : Fin u → ℝ) (ha : a = 0)
    (W : Representations.{0} (originalGradedLeviPair u a)) (hw : W.IsHarishChandra)
    {ξ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin u) ℝ)) →ₐ[ℂ] ℂ}
    (h : HasInfinitesimalCharacter (W.action.comp (zeroGradeLieEquiv a ha).toLieHom) ξ) :
    HasInfinitesimalCharacter (zeroGradeObject a ha W hw).obj.lieAction ξ :=
  character_of_lie_transport (zeroGradeObject_lieAction a ha W hw) h

set_option maxHeartbeats 820000 in
include n μ hμ hc X δ hX hlow hweight h23 S in
private theorem selected_principal_lowest :
    ∃ δ₀ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)).coaction δ₀ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ₀
        (originalNativeCompactWeight r (fun j ↦ (μ₀ j : ℂ))) :=
  lowest_on_zeroGradeObject (c₂) (hc₂) S.W S.W_harishChandra (μ₀)
    (originalContentSelectedZero_prescribed_lowest n μ hμ hc (Cfine) X (I₀) h23 rfl S)

set_option maxHeartbeats 730000 in
include n μ hμ hc X δ hX hlow hweight h23 S Λ hχ hΛ in
/-- The actual selected residual representation is a subquotient of an
ordinary fine principal series. Its split parameters have exactly the
absolute full-character coordinates on the original zero-content axes.
The residual lowest type, its zero compact parameter and its full
infinitesimal character are conclusions of the preceding correspondences. -/
theorem originalContentSelectedZero_actual_principal_data
    (h41 : (originalZeroFinePrincipalData r).Proposition41cStatement) :
    ∃ δ₀ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)).coaction δ₀ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ₀
        (originalNativeCompactWeight r (fun j ↦ (μ₀ j : ℂ))) ∧
      ∃ (γ : Representations.{0} (zeroSignCartanPair r)) (ν : Module.Dual ℂ (Fin r → ℂ)),
        OrdinaryInduction.IsFineAt γ 0 ∧ Module.finrank ℂ γ.V = 1 ∧
        (originalZeroFinePrincipalData r).FineOccurs γ δ₀ ∧
        Representations.IsSubquotient (Y₀).obj
          ((originalZeroFinePrincipalData r).principal γ ν) ∧
        (∀ j, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).im = 0) ∧
        Finset.univ.val.map (fun j : Fin r ↦ |((b).repr (Ψ)
          (contentLevelIndex c 0 j)).re|) =
          Finset.univ.val.map (fun j ↦
            |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).re|) := by
  have hY₀ := zeroGradeObject_irreducible (c₂) (hc₂) S.W
    S.W_harishChandra S.W_irreducible
  let ψ₀ : selectedZeroFullParameterSpace r := zeroFactorFullParameter c (Zfine).parameter
  have hψ := zero_character_on_object (c₂) (hc₂) S.W S.W_harishChandra
    (selected_zero_central_character n μ hμ hc X δ hX hlow hweight h23 S)
  have hreal := (originalContent_corresponding_real_absoluteSpectrum n μ hμ hc
    (Cfine) X hX (I₀).weight (I₀).lambdaA (Zfine) Λ hχ hΛ).1
  have hcoord (j : Fin r) : (originalNativeFullWeightBasis r).repr ψ₀ j =
      (b).repr (Ψ) (contentLevelIndex c 0 j) := by
    have he := zeroFactorFullParameter_add_rhoU n μ hμ hc (Zfine).parameter
    exact (congrArg (fun ψ : selectedZeroFullParameterSpace r ↦
      (originalNativeFullWeightBasis r).repr ψ j) he).symm.trans
        (zeroFactorFullParameter_coordinates c (Ψ) j)
  exact principal_of_prescribed_weight r h41 (Y₀) (μ₀)
    (zeroContentFibreWeight_antitone μ hμ) (zeroContentFibreWeight_compactParameter μ hμ) ψ₀
    (fun j ↦ (b).repr (Ψ) (contentLevelIndex c 0 j)) hcoord
    (fun j ↦ hreal (contentLevelIndex c 0 j)) hY₀ hψ
    (selected_principal_lowest n μ hμ hc X δ hX hlow hweight h23 S)

end ClassicalFPP.SectionFour
