import ClassicalFPP.CompactBottomLayerSignature

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : GKModule.{u} Q.leviPair)
  (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  [EnoughProjectives (GKModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))]

local notation "UM" => StableSubmodule.asGKModule (Q.oppositeInducedCompactSubmodule hC Z)
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local instance rightLiftTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance rightLiftQuotientAddGroup : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance rightLiftSourceAddGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance rightLiftQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance rightLiftSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local instance rightLiftMultiplicityAddGroup :
    AddCommGroup (TauCeti.Comodule.Hom ℂ B (QT) (U)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "M" => TauCeti.Comodule.Hom ℂ B (QT) (U)

variable (hreal : P.AdjointDefinedOverReal)
  (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
  (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)

local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "bottom" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "lift" => Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hpos

/-- The Levi multiplicity tensor is sent to the canonical bottom layer of
right induction using the compact middle-degree comparison. -/
def rightBottomLayerLeviTensorLift (E₀ : BK ≅ RK) :
    M ⊗[ℂ] (QT) →ₗ[ℂ] (X).V :=
  (linearMap (bottom)).comp ((linearMap (E₀.hom.app (UM))).comp (lift))


local notation "rLift" => Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hpos
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

/-- The canonical right lift of a Levi multiplicity tensor lies in the
ambient isotypic space of the specified compact type. -/
theorem rightBottomLayerLeviTensorLift_range_le_isotypic (E₀ : BK ≅ RK) :
    LinearMap.range (rLift E₀) ≤ LinearMap.range (homTensorEvaluation T ((ResK).obj X)) := by
  let g : ((BK).obj (UM)) ⟶ (ResK).obj X := E₀.hom.app (UM) ≫ bottom
  let F := homTensorEvaluation T ((BK).obj (UM))
  let G := homTensorEvaluation T ((ResK).obj X)
  have hg (t : ((T ⟶ (BK).obj (UM)) ⊗[ℂ] T.V)) : linearMap g (F t) ∈ LinearMap.range G := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy =>
      simpa only [map_add] using Submodule.add_mem (LinearMap.range G) hx hy
    | tmul f v =>
      exact ⟨(f ≫ g) ⊗ₜ[ℂ] v, by
        simp only [F, G, homTensorEvaluation_tmul, linearMap_comp, LinearMap.comp_apply]⟩
  rintro _ ⟨x, rfl⟩
  have hx : (lift) x ∈ LinearMap.range F := by
    have h := Q.compactBottomLayerLeviTensorEvaluation_range D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z T
    have hx : (lift) x ∈ LinearMap.range (Q.compactBottomLayerLeviTensorEvaluation D hD hDfin
        S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T) :=
      ⟨TensorProduct.map (LinearMap.id : M →ₗ[ℂ] M)
        (Q.compactBottomLayerQuotientSection hC hB T hreal bT hpos) x, rfl⟩
    exact (congrArg (fun S : Submodule ℂ ((BK).obj (UM)).V ↦ (lift) x ∈ S) h).mp hx
  obtain ⟨y, hy⟩ := hx
  have h : linearMap g (F y) = (rLift E₀) x := congrArg (linearMap g) hy
  exact h ▸ hg y

end ClassicalFPP.ProperThetaStableParabolic
