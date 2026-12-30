import ClassicalFPP.BottomLayerInducingHighestWeight
import ClassicalFPP.RightBottomLayerTensorSurvival

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A₀ B g₀ ι κ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{0} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [pA : EnoughProjectives (Representations.{0} Q.ambientPair)]
  [pQ : EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup hC))]

local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

variable {d : CompactWeightData P}
  (C : BottomLayerCartan d Q)

include S hS hB j₀ hj₀ pQ in
/-- The inducing form restricts nondegenerately to each Levi isotypic
space whose shifted highest weight is the highest weight of a compact type. -/
theorem inducingIsotypic_nondegenerate_of_shifted_highestWeight
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hZ : bZ.toForm.Nondegenerate)
    (δ : CompactType A₀) (τ : LeviCompactType B) (μ ξ : C.Weight)
    (hδ : d.IsHighestWeight δ μ) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (p : (P.compactTypeGKModule hC δ).InvariantHermitianForm
      (P.compactLiePairConjugation hC hreal))
    (hp : ∀ v : (P.compactTypeGKModule hC δ).V, v ≠ 0 → 0 < (p.toForm v v).re) :
    (bZ.toForm.domRestrict₁₂ (τ.isotypic Z.coaction) (τ.isotypic Z.coaction)).Nondegenerate := by
  let T := P.compactTypeGKModule hC δ
  let _ : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ))
  have hT : T.IsIrreducible := P.compactTypeGKModule_irreducible hC δ
  let OT := Q.compactOppositeTypeCoefficient hC hB T
  let _ : FiniteDimensional ℂ OT.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let W := Q.CompactOppositeNilradicalCoinvariants hC hB OT
  let U := Q.CompactOppositeDeterminantLeviSpace hC hB Z
  let _ : AddCommGroup W := Submodule.Quotient.addCommGroup _
  let _ : AddCommGroup U := TensorProduct.addCommGroup
  let _ := Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
  let _ := Q.compactOppositeDeterminantLeviCoaction hC hB Z
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T C.ambientConnected
    hT hreal p hp
  let ev := RationalComodule.evaluation (A := B) («U» := W) (V := U)
  let e := RationalComodule.evaluationEquiv (B := B) («U» := W) (V := U) hB hs
  obtain ⟨eZ, heZ⟩ := Q.exists_compactBottomLayerInducingIsotypicEquiv_evaluationRange
    hC hB Z C δ φ τ μ ξ hδ hτ hshift
  let g := eZ.trans e.symm
  let b := Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ
  let a := (b.comp ev).compl₂ ev
  have ha : a.Nondegenerate :=
    Q.compactBottomLayerCoefficientTensor_nondegenerate S hS hC hB j₀ hj₀ Z T hreal
      φ bZ p hp C.ambientConnected hT hZ
  have hg (v : τ.isotypic Z.coaction) :
      ev (g v) = (Q.compactBottomLayerInducingIsotypicEquiv hC hB Z φ τ v : U) := by
    have h : ev (e.symm (eZ v)) = (eZ v : U) :=
      congrArg Subtype.val (e.apply_symm_apply (eZ v))
    exact h.trans (heZ v)
  have hform (v w : τ.isotypic Z.coaction) :
      a (g v) (g w) = bZ.toForm (v : Z.V) (w : Z.V) :=
    (congrArg₂ (fun x y : U ↦ b x y) (hg v) (hg w)).trans
      (Q.compactBottomLayerInducingIsotypicEquiv_form hC hB Z φ τ hreal bZ v w)
  constructor
  · intro v hv
    have hzero : g v = 0 := ha.1 (g v) (fun w ↦
      (congrArg (a (g v)) (g.apply_symm_apply w)).symm.trans
        ((hform v (g.symm w)).trans (hv (g.symm w))))
    exact g.injective (hzero.trans g.map_zero.symm)
  · intro v hv
    have hzero : g v = 0 := ha.2 (g v) (fun w ↦
      (congrArg (fun z ↦ a z (g v)) (g.apply_symm_apply w)).symm.trans
        ((hform (g.symm w) v).trans (hv (g.symm w))))
    exact g.injective (hzero.trans g.map_zero.symm)

end ClassicalFPP.ProperThetaStableParabolic
