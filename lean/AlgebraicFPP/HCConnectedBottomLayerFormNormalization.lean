import ClassicalFPP.ExternalBottomLayerNormalization
import ClassicalFPP.RationalConnectedSesquilinearForm
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCAlgebraicHermitianScalarUniqueness
import AlgebraicFPP.HCExternalBottomLayerNormalization
import AlgebraicFPP.HCRealPointHermitianPairForm

noncomputable section

open LieAlgebra ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀

/-- Connectedness and infinitesimal invariance extend the given form to
the complex algebraic points of the compact pair. -/
def ABPTV.InvariantHermitianForm.toPairForm_of_connected (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (hP : P.AdjointDefinedOverReal) (hA : AlgebraicPointsSeparate A)
    (hconn : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (H : ABPTV.InvariantHermitianForm (P := P) ρX X) :
    (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).InvariantHermitianForm (P.pairCoordinatesConjugation hP) where
  toForm := H.toForm
  hermitian := H.property.1
  lieInvariant := H.complexLieInvariant X
  compactInvariant := by
    let γ := P.pairCoordinatesConjugation hP
    letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
      Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
    intro p v w
    apply sesquilinear_invariant_of_connected γ.coordinate hA hconn (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction H.toForm
      _ p v w
    intro D x y
    let T := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
    have hdiff (E : AlgebraicGroupLieAlgebra ℂ A) (z : X.obj.V) :
        LinearMap.tensorComponent (tangentFunctional A E) ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction.coact z) =
          X.obj.lieAction (P.inclusion E) z := (LinearMap.congr_fun (T.differential E) z).symm
    rw [hdiff, hdiff, ← γ.inclusion D]
    have h := H.complexLieInvariant X (γ.lie (P.inclusion D)) x y
    change H.toForm (X.obj.lieAction (γ.lie (P.inclusion D)) x) y =
      H.toForm x (-X.obj.lieAction (γ.lie (γ.lie (P.inclusion D))) y) at h
    rw [γ.involutive, map_neg] at h
    exact eq_neg_iff_add_eq_zero.mp h

namespace ABPTV.CorrespondingLeviDatum

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : Langlands.HarishChandra.HC.{u} ρX.pair} {μ lambdaA : C.Weight}
  (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The same embeddings compare every nondegenerate ambient form with
the fixed inducing form, with one scalar for all the isotypic spaces. -/
theorem hasReferenceBottomLayerSignatures_of_connected_fixed
    {ι : Type u} [DecidableEq ι] (T : ι → TauCeti.Subcoalgebra ℂ A)
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    (i₀ : ι) (hi₀ : (T i₀).toSubmodule = ℂ ∙ (1 : A))
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (H₀ : ABPTV.InvariantHermitianForm (P := P) ρX X) (hH₀ : H₀.Nondegenerate)
    (b : Z.LeviForm) (hfixed : Z.HCHasFixedFormBottomLayerSignatures H₀ b) :
    Z.HCHasReferenceBottomLayerSignatures b := by
  intro H hH
  have hHne : H.toForm ≠ 0 := by
    letI : Nontrivial X.obj.V := hX.1
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
    intro hz
    apply hv
    apply hH.1 v
    intro w
    exact LinearMap.congr_fun (LinearMap.congr_fun hz v) w
  let F₀ := H₀.toPairForm_of_connected X C.realAdjoint C.ambientPoints C.ambientConnected
  let F := H.toPairForm_of_connected X C.realAdjoint C.ambientPoints C.ambientConnected
  obtain ⟨r, hr, hscale⟩ := ABPTV.pair_forms_scalar_of_finiteMultiplicity X
    (P.pairCoordinatesConjugation C.realAdjoint) C.ambientPoints P.preservesBracket
    T hT hTfin i₀ hi₀ hX F₀ F hH₀ hHne
  change H.toForm = (r : ℂ) • H₀.toForm at hscale
  obtain ⟨c, hc, hcomparison⟩ := hfixed
  refine ⟨r * c, mul_ne_zero hr hc, ?_⟩
  intro τ Δ hτ hξ hdom
  obtain ⟨hocc, hemb⟩ := hcomparison τ Δ hτ hξ hdom
  refine ⟨hocc, fun σ hσ ↦ ?_⟩
  obtain ⟨e, himage⟩ := hemb σ hσ
  refine ⟨⟨e.map, e.injective, ?_⟩, himage⟩
  intro v w
  rw [hscale]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [e.form_eq, Complex.ofReal_mul, mul_assoc]

end ABPTV.CorrespondingLeviDatum

end ClassicalFPP
