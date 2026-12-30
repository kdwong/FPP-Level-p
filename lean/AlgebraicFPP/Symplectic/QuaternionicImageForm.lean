import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicPairing
import AlgebraicFPP.Symplectic.SelectedPairingForm
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicMovingActionCore

/-! The form on a quaternionic constituent from the opposite standard pairing. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 11900000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryStandardModule

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => points ℝ (Spec (CommRingCat.of R[r])) ℝ

private local instance imagePointTopology (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology (Spec (CommRingCat.of R[r]))
private local instance imagePointTopologicalGroup (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of R[r]))
private local instance imagePointT2 (r : ℕ) : T2Space K[r] :=
  realPoints_t2Space (Spec (CommRingCat.of R[r]))
private local instance imagePointCompact (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r
private local instance imageProductMeasurable (r t : ℕ) : MeasurableSpace (K[r] × K[t]) :=
  borel _
private local instance imageProductBorel (r t : ℕ) : BorelSpace (K[r] × K[t]) := ⟨rfl⟩

set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.AllParameterEvaluations
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 450000

variable (s m : ℕ)
local notation "ε₀" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P₀" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "κ" => productPointHom R[s + m] R[s]
    (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])

/-- In a quaternionic standard module and its opposite, the distinguished
compact type of multiplicity one determines a form on each simple image
in which that type occurs. -/
abbrev quaternionic_selected_image_form
    (lam : Weight s) (x : Fin s → ℝ)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) :=
  form_of_selected_pairing (L := ↥(quaternionicSymplecticRealLie (ε₀)))
    (C := ℂ ⊗[ℝ] (R[s + m] ⊗[ℝ] R[s])) (D := Fin δ.dim → ℂ)
    (K := K[s + m] × K[s]) (P := (P₀).pairCoordinates)
    (κ) (quaternionicCompactPair_real_points (s + m) s).1
    (quaternionicCompact_isLinearlyReductive (s + m) s)
    (continuous_productPointHom R[s + m] R[s] _ _
      (CompactRealPoints.continuous_evaluation R[s + m])
      (CompactRealPoints.continuous_evaluation R[s]))
    δ.action δ.simple (quaternionic_standard_opposite_pairing s m lam x)

end ClassicalFPP.SectionFive
