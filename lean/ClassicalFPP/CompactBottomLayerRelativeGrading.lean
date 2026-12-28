import ClassicalFPP.CompactLeviExteriorGrading
import ClassicalFPP.CompactRelativeGrading
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.InfinitesimalTensorGrading
import ClassicalFPP.OppositeInducedBottomGrading

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.Representations ClassicalFPP.LieCochain
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "Wq" => P.k ⧸ (H).toSubmodule
local notation "c" => quotientAdjointComodule (H) (MPair) (L) (hi) hB
local notation "t" => C.tangent C.compactGrading
local notation "r" => Q.compactLiePairRestriction hC
local notation "X" => fun Z ↦
  (restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))
local notation "U" => fun Z ↦ Q.oppositeInducedCompactSubmodule hC Z
local notation "f" => fun Z ↦ ofMap ((U Z).inclusion) ((U Z).inclusion_intertwines)

/-- The compact grading tangent maps to the parabolic grading element in
the ambient Lie algebra. -/
theorem ambient_inclusion_tangent_compactGrading :
    Q.ambientPair.inclusion t = (Q.grading : ℂ ⊗[ℝ] g₀) :=
  (DFunLike.congr_fun Q.levi_inclusion t).symm.trans
    (congrArg Subtype.val C.levi_inclusion_tangent_compactGrading)

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor of the exterior term and the restricted contragredient is
spanned by grading eigenvectors, with a lower bound determined by the
highest weight and the trace on the compact radical. -/
theorem fixedExteriorTensor_grading_bound
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0)
    (n : ℕ) :
    letI : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
    let Td := finiteDualModule hB (restrictCompact r T)
    letI := Td.coaction
    letI := exteriorPowerComodule (c) n
    letI := tensor ℂ B (⋀[ℂ]^n Wq) Td.V
    letI : AddCommGroup ((⋀[ℂ]^n Wq) ⊗[ℂ] Td.V) := TensorProduct.addCommGroup
    let A : Module.End ℂ ((⋀[ℂ]^n Wq) ⊗[ℂ] Td.V) :=
      CompactHecke.comoduleAction ((⋀[ℂ]^n Wq) ⊗[ℂ] Td.V) (toConv (tangentFunctional B t))
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      ∀ z : ℂ, z.re < -((μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re) →
        A.eigenspace z = ⊥ := by
  let _ : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let Td := finiteDualModule hB (restrictCompact r T)
  let _ := Td.coaction
  let _ := exteriorPowerComodule (c) n
  have ht : (MPair).inclusion t = Q.compactGradingElement :=
    Subtype.ext ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) t).trans
      C.ambient_inclusion_tangent_compactGrading)
  obtain ⟨hdiag, _, hmax⟩ := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  obtain ⟨hdual, hdualBound⟩ := finiteDualModule_eigenspace_lower_bound hB (restrictCompact r T)
    Q.compactGradingElement (μ C.compactGrading).re hdiag hmax
  have hD : Td.action Q.compactGradingElement = coactComponent (tangentFunctional B t) (M := Td.V) := by
    rw [← ht]
    exact Td.differential t
  change (⨆ z : ℂ, (Td.action Q.compactGradingElement).eigenspace z) = ⊤ at hdual
  change ∀ z : ℂ, z.re < -(μ C.compactGrading).re →
    (Td.action Q.compactGradingElement).eigenspace z = ⊥ at hdualBound
  rw [hD] at hdual hdualBound
  obtain ⟨he, hbound⟩ := Q.compactLeviQuotientExterior_grading_bound hC hB t ht n
  have h := differential_tensor_eigenspace_lower_bound (V := ⋀[ℂ]^n Wq) (W := Td.V) t
    (-(Q.compactRadicalTrace hC hB t).re) (-(μ C.compactGrading).re) he hdual hbound hdualBound
  exact ⟨h.1, fun z hz ↦ h.2 z (by linarith)⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- For compact highest weights differing by the noncompact determinant
shift, the bottom-layer coefficient inclusion induces an isomorphism
on the relative chains computing the multiplicity in normalized opposite
induction. -/
theorem compactBottomLayer_relativeTensorChainMap_isIso
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : Representations.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    letI : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
    IsIso (compactPairRelativeCoefficientChainMap (H) (MPair) (L)
      (Q.compactLieAtLeviGroup_preservesBracket hC) (hi) hB
      ((tensorRight (finiteDualModule hB (restrictCompact r T)) hB).map (f Z))) := by
  letI : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let Td := finiteDualModule hB (restrictCompact r T)
  let μ := ξ + C.noncompactShift
  let s := ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi
  have hs : s.re = (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re := by
    change (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi).re = _
    rw [C.determinantTrace_eq_compactRadicalTrace_add_noncompactShift]
    simp only [μ, LinearMap.add_apply, Complex.add_re]
    ring
  obtain ⟨hd, hb⟩ := Q.oppositeInducedCompactSubmodule_contains_lowest_grading hC Z t C.ambient_inclusion_tangent_compactGrading s
    (C.normalizedLevi_grading_of_occurring_highestWeight Z param hχ τ ξ hξ hocc)
  have hc : (X Z).coaction = (Q.oppositeInducedPair (Q.normalizedLevi Z)).coaction :=
    inflate_coaction P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC) (Q.oppositeInducedPair (Q.normalizedLevi Z))
  rw [← hc] at hd hb
  exact compactPairRelativeTensorChainMap_isIso_of_weight_bound (H) (MPair) (L)
    (Q.compactLieAtLeviGroup_preservesBracket hC) (hi) hB
    (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
    (Q.compactLeviTangentPair_full hC hB) S hS j₀ hj₀ t (f Z) Td
    Subtype.val_injective s.re hd hb (fun n ↦ (C.fixedExteriorTensor_grading_bound T hT μ v hv hcart hpos n).1)
    (fun n z hz ↦ (C.fixedExteriorTensor_grading_bound T hT μ v hv hcart hpos n).2 z (hs ▸ hz))

end ClassicalFPP.BottomLayerCartan
