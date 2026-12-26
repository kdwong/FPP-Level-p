import ClassicalFPP.SectionFourSelectedZeroFactor
import ClassicalFPP.SectionFourZeroPrincipalData
import ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
import ClassicalFPP.SectionFourZeroFactorParameterCoordinates
import ClassicalFPP.SectionFourZeroFactorCharacter
import ClassicalFPP.SectionFourZeroFactorInclusion

/-! Actual principal-series parameters of the selected zero-content factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification
private abbrev selectedZeroFullParameterSpace (m : ℕ) :=
  Module.Dual ℂ (originalNativeFullCartan m)

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalSymplecticCartanPair n) V)
  (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
  (hlow : (originalNativeCompactWeightData n).IsLowest X.compactAction δ)
  (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : Theorem23Statement (originalSymplecticCartanPair n))

local notation "Cfine" => originalContentBottomLayerCartan n μ hμ hc
local notation "Qfine" => originalContentParabolic n μ hμ hc
local notation "I₀" => (show BottomLayerInput (Cfine) X from
  originalContentBottomLayerInput n μ hμ hc X δ hX hlow hweight)
local notation "Zfine" => BottomLayerInput.selectedLevi (C := (Cfine)) (X := X) (I₀) h23
local notation "c" => signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "c₂" => c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
local notation "hc₂" => zeroContentProductAxes_zero_grading c
local notation "μ₀" => zeroContentFibreWeight μ
local notation "b" => originalNativeFullWeightBasis n
local notation "Ψ" => @Add.add (selectedZeroFullParameterSpace n) inferInstance
  (Zfine).parameter (Qfine).rhoU

variable
  (S : OriginalContentSelectedZeroFactors n μ hμ hc
    (originalContentBottomLayerCartan n μ hμ hc) X
    (show BottomLayerInput (originalContentBottomLayerCartan n μ hμ hc) X from
      originalContentBottomLayerInput n μ hμ hc X δ hX hlow hweight) h23)
  (Λ : selectedZeroFullParameterSpace n)
  (hχ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
  (hΛ : ∀ i : Fin n, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)

local notation "Y₀" => zeroGradeHarishChandraAction (c₂) (hc₂) S.W S.W_harishChandra

include n μ hμ hc X δ hX hlow hweight h23 S Λ hχ hΛ in
/-- The actual selected residual representation is a subquotient of an
ordinary fine principal series. Its split parameters have exactly the
absolute full-character coordinates on the original zero-content axes.
The residual lowest type, its zero compact parameter and its full
infinitesimal character are conclusions of the preceding correspondences. -/
theorem originalContentSelectedZero_actual_principal_data
    (h41 : (originalZeroFinePrincipalData r).Proposition41cStatement) :
    ∃ δ₀ : CompactType (compactSymplecticCoordinateAlgebra r),
      (originalNativeCompactWeightData r).IsLowest (Y₀).compactAction δ₀ ∧
      (originalNativeCompactWeightData r).IsHighestWeight δ₀
        (originalNativeCompactWeight r (fun j ↦ (μ₀ j : ℂ))) ∧
      ∃ (γ : GKModule.{0} (zeroSignCartanPair r)) (ν : Module.Dual ℂ (Fin r → ℂ)),
        OrdinaryInduction.IsFineAt γ 0 ∧ Module.finrank ℂ γ.V = 1 ∧
        (originalZeroFinePrincipalData r).FineOccurs γ δ₀ ∧
        GKModule.IsSubquotient (Y₀).toGKModule
          ((originalZeroFinePrincipalData r).principal γ ν) ∧
        (∀ j, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).im = 0) ∧
        Finset.univ.val.map (fun j : Fin r ↦ |((b).repr (Ψ)
          (contentLevelIndex c 0 j)).re|) =
          Finset.univ.val.map (fun j ↦
            |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).re|) := by
  obtain ⟨δ₀, hδ₀, hw₀⟩ := originalContentSelectedZero_prescribed_lowest n μ hμ hc
    (Cfine) X (I₀) h23 rfl S
  have hY₀ := zeroGradeHarishChandraAction_irreducible (c₂) (hc₂) S.W
    S.W_harishChandra S.W_irreducible
  let ψ₀ : selectedZeroFullParameterSpace r := zeroFactorFullParameter c (Zfine).parameter
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule
    (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    (D := ℂ ⊗[ℝ]
      (compactLeviCoordinateAlgebra (nonzeroContentIndexSet c).card
        (c ∘ (zeroContentProductAxes c).symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra r (c₂)))
    (zeroContentProductComplexHopfEquiv c).toBialgHom.toCoalgHom (Zfine).inducing.coaction
  let T : S.W.V ⊗[ℂ] S.Y.V →ₗ[ℂ] (Zfine).inducing.V :=
    S.E.toLinearMap.comp (TensorProduct.comm ℂ S.W.V S.Y.V).toLinearMap
  have hT : Function.Injective T :=
    S.E_bijective.1.comp (TensorProduct.comm ℂ S.W.V S.Y.V).injective
  have hT_tmul (v : S.W.V) (w : S.Y.V) : T (v ⊗ₜ[ℂ] w) = S.E (w ⊗ₜ[ℂ] v) := by
    exact congrArg S.E (TensorProduct.comm_tmul (R := ℂ) (M := S.W.V) (N := S.Y.V) v w)
  have hLie (x : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ)
      (v : S.W.V) (w : S.Y.V) : T ((Y₀).lieAction x v ⊗ₜ[ℂ] w) =
      (Zfine).inducing.action (zeroFactorProductLieEquiv c (x, 0)) (T (v ⊗ₜ[ℂ] w)) := by
    have he := S.E_lie 0 (zeroGradeLieEquiv (c₂) (hc₂) x) w v
    change S.E (S.Y.action 0 w ⊗ₜ[ℂ] v +
      w ⊗ₜ[ℂ] S.W.action (zeroGradeLieEquiv (c₂) (hc₂) x) v) =
        (Zfine).inducing.action (contentLeviProductLieJoin c (zeroContentProductAxes c)
          (0, zeroGradeLieEquiv (c₂) (hc₂) x)) (S.E (w ⊗ₜ[ℂ] v)) at he
    simpa only [hT_tmul, zeroGradeHarishChandraAction_lieAction (c₂) (hc₂) S.W S.W_harishChandra,
      LieHom.comp_apply, LieEquiv.coe_toLieHom, zeroFactorProductLieEquiv_right c x,
      map_zero, LinearMap.zero_apply,
      TensorProduct.zero_tmul, zero_add] using he
  letI : Nontrivial S.Y.V := S.Y_irreducible.1
  obtain ⟨w, hw⟩ := exists_ne (0 : S.Y.V)
  have hψ : (Y₀).HasInfinitesimalCharacter
      ((originalLowestPositiveCartan r (μ₀) (zeroContentFibreWeight_antitone μ hμ)).centralCharacter ψ₀) :=
    originalContent_zeroFactor_hasInfinitesimalCharacter n μ hμ hc
      (Zfine).inducing (Zfine).parameter (Zfine).character
      (V := S.W.V) (W := S.Y.V) (Y₀).lieAction T hT hLie w hw
  have hreal := (originalContent_corresponding_real_absoluteSpectrum n μ hμ hc
    (Cfine) X hX (I₀).weight (I₀).lambdaA (Zfine) Λ hχ hΛ).1
  have hcoord (j : Fin r) : (originalNativeFullWeightBasis r).repr ψ₀ j =
      (b).repr (Ψ) (contentLevelIndex c 0 j) := by
    have he := zeroFactorFullParameter_add_rhoU n μ hμ hc (Zfine).parameter
    exact (congrArg (fun ψ : selectedZeroFullParameterSpace r ↦
      (originalNativeFullWeightBasis r).repr ψ j) he).symm.trans
        (zeroFactorFullParameter_coordinates c (Ψ) j)
  have hψreal (j : Fin r) : ((originalNativeFullWeightBasis r).repr ψ₀ j).im = 0 :=
    (congrArg Complex.im (hcoord j)).trans (hreal _)
  have hprincipal := originalZero_exists_actual_principal_parameter
      (V := S.W.V) r h41 (Y₀) (μ₀)
      (zeroContentFibreWeight_antitone μ hμ) δ₀ hY₀ hδ₀ hw₀
      (zeroContentFibreWeight_compactParameter μ hμ) ψ₀ hψ hψreal
  obtain ⟨γ, ν, hγ, hdim, hocc, hsel, hν, hspectrum⟩ := hprincipal
  refine ⟨δ₀, hδ₀, hw₀, γ, ν, hγ, hdim, hocc, hsel, hν, ?_⟩
  refine Eq.trans ?_ hspectrum
  unfold coordinateAbsoluteRealSpectrum
  apply Multiset.map_congr rfl
  intro j _
  exact congrArg (fun z : ℂ ↦ |z.re|) (hcoord j).symm

end ClassicalFPP.SectionFour
