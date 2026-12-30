import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryRestrictedGrade
import AlgebraicFPP.CompactMatrixBound

/-! A dominant diagonal bounds every weight of the restricted compact type. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

variable (b : Fin d.length → ℝ) (hb : StrictMono b)

include hb in
theorem restricted_grade_bound (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) =
      diagonal (fun i ↦ (b (d.coordinateBlock i) : ℂ))) :
    let τ := F.compactType μ hμ
    letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
    GradeBound (RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H)
      (∑ i, μ.matrixEntry i * (b (d.coordinateBlock i) : ℂ)).re := by
  let τ := F.compactType μ hμ
  letI := τ.action
  let R₀ := Q.compactRestriction
  letI := corestrictRationalComodule R₀.coordinate.toCoalgHom τ.action
  let r (i : I) := b (d.coordinateBlock i)
  have hm : C.compactMatrixMap (R₀.tangent H) = diagonal (fun i ↦ (r i : ℂ)) :=
    (congrArg C.lie (DFunLike.congr_fun R₀.inclusion_eq H).symm).trans hH
  have hr (i j : I) (hs : row p q i = row p q j) (h : i < j) : r j ≤ r i := by
    apply hb.monotone
    exact le_of_not_gt (fun he ↦ not_lt_of_ge (d.height_antitone hd i j hs h)
      ((height_le (d := d) i j).mpr he))
  obtain ⟨v,hv,hd',he⟩ := C.highest_units hc μ hμ
  change GradeBound (RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H) _
  rw [R₀.restricted_action τ.action H]
  exact matrix_grade_bound C.compactMatrixMap C.compactMatrixMap_injective
    (RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)) (row p q) r
    μ.matrixEntry (fun X ↦ (C.compactMatrixMap_range _).mp ⟨X,rfl⟩)
    (fun i j h ↦ (C.compactMatrixMap_range _).mpr (single_compact i j h 1))
    hr (R₀.tangent H) hm v hd' he (C.compact_generates τ v hv)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
