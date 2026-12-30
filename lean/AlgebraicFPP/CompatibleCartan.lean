import ClassicalFPP.CompactBottomCartan
import AlgebraicFPP.CompactLeviConnected

/-! Construction of the Cartan data of Theorem 2.3 from compatible positive systems. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactWeightData
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B)
local notation "𝔤" => ℂ ⊗[ℝ] g

open RationalComodule

/-- The prescribed compact Cartan lies in the full Cartan, and an element
of the open compact chamber gives the chosen signs of the full roots
with nonzero restriction. -/
structure CompatibleChambers where
  contains (T : D.h) : T.val.val ∈ Q.C.h
  positive : D.h
  compact (a : D.h.root) :
    0 < (a.val positive).re ↔ 0 < (a.val D.positiveElement).re
  regular (a : Q.C.h.root) :
    (Q.C.rootSystem.root a).comp (D.includeInCartan Q.C contains) ≠ 0 →
    (a.val (D.includeInCartan Q.C contains positive)).re ≠ 0
  full (a : Q.C.h.root) :
    (Q.C.rootSystem.root a).comp (D.includeInCartan Q.C contains) ≠ 0 →
    (Q.C.rootBase.IsPos a ↔ 0 < (a.val (D.includeInCartan Q.C contains positive)).re)

variable {D Q}

theorem compact_grading_projection (hD : D.HasKillingNorm)
    (h : ∀ T : D.h, T.val.val ∈ Q.C.h) :
    D.includeInCartan Q.C h (D.projectToCartan Q.C hD h Q.grading) = Q.grading := by
  apply Subtype.ext
  change (D.projectToCartan Q.C hD h Q.grading).val.val = _
  have hk : Q.grading.val ∈ P.k := by
    obtain ⟨T,hT⟩ := Q.imaginary_compact
    exact ⟨Complex.I ⊗ₜ[ℝ] T,hT.symm⟩
  rw [D.projectToCartan_apply]
  change (1 / 2 : ℂ) • (Q.grading.val + complexificationLieEquiv P.theta Q.grading.val) = _
  rw [P.complexificationTheta_fixed hk,← two_smul ℂ Q.grading.val,smul_smul]
  norm_num

/-- The bottom-layer datum at a compatible pair of chambers. The
centralizer, tangent lift and weight pairing are derived from the pair. -/
def CompatibleChambers.bottom [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (S : D.CompatibleChambers Q) (hD : D.HasKillingNorm)
    (hK : ∀ x : ℂ ⊗[ℝ] A, x * x = x → x = 0 ∨ x = 1)
    (hP : P.AdjointDefinedOverReal) : BottomLayerCartan D Q :=
  let ι := D.includeInCartan Q.C S.contains
  let π := D.projectToCartan Q.C hD S.contains
  let he := D.restricted_killing_form Q.C ι π (fun _ ↦ rfl)
    (D.projectToCartan_apply Q.C hD S.contains) hD
  { ambientPoints := by
      letI : IsReduced (ℂ ⊗[ℝ] A) := isReduced_hopf_overComplex
      exact algebraicPointsSeparate_of_reduced_finiteType _
    leviPoints := Q.compactLevi_points
    ambientConnected := hK
    leviConnected := Q.compactLevi_connected hK
    realAdjoint := hP
    includeCompact := ι
    include_eq := fun _ ↦ rfl
    projectCompact := π
    project_eq := D.projectToCartan_apply Q.C hD S.contains
    tangent := (D.exists_tangent Q S.contains).choose
    tangent_eq := (D.exists_tangent Q S.contains).choose_spec
    compactGrading := π Q.grading
    grading_eq := compact_grading_projection hD S.contains
    positiveElement := S.positive
    regular := S.regular
    positive_full := S.full
    positive_compact := S.compact
    form := Q.C.scaledKillingForm he.choose_spec.choose
    form_agrees := he.choose_spec.choose_spec }

end ClassicalFPP.CompactWeightData
