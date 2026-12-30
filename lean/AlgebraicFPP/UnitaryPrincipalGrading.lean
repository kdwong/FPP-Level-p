import AlgebraicFPP.UnitaryCentralGrade
import AlgebraicFPP.UnitaryInflatedHeight

/-! The scalar of the normalized coefficient on a strictly increasing block grading. -/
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
theorem principal_grading (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {U : Representations.{0} Q.parabolicPair} (hu : Q.IsNormalizedInflation Z U) :
    let c := fun i ↦ (b (d.coordinateBlock i) : ℂ)
    ∃ a : Q.stage.NegativeGrading,
      C.lie (Q.ambientPair.inclusion a.tangent) = diagonal c ∧
      ∀ v, U.action a.grading v =
        (d.compactSum c + ∑ i, d.lowestWeight.matrixEntry i * c i) • v := by
  let r (i : I) := b (d.coordinateBlock i)
  let c := fun i ↦ (r i : ℂ)
  obtain ⟨H,hH⟩ := Q.block_diagonal c
  let z := Q.parabolicPair.inclusion H
  have he : Q.ambientPair.inclusion H = z.val :=
    (DFunLike.congr_fun Q.parabolic_inclusion.1 H).symm
  have hp (x : g) :
      x ∈ Q.stage.parabolic ↔ ∀ i j, r i < r j → C.lie x i j = 0 := by
    simp only [r,hb.lt_iff_lt]
    exact Q.parabolic_entries x
  let a := Q.stage.matrixGrading C.lie r hp z ((congrArg C.lie he.symm).trans hH) H he
  have hz := Q.principal_central_grade hd hZ H (fun k ↦ (b k : ℂ)) hH
  refine ⟨a,hH,?_⟩
  obtain ⟨e,h,_⟩ := hu
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  change U.action (Q.parabolicPair.inclusion H) (e w) =
    (d.compactSum c + ∑ i, d.lowestWeight.matrixEntry i * c i) • e w
  rw [h,Q.projection_tangent,Q.tangent_radical_trace H c hH,hz,
    d.lowest_diagonal_identity hd c,map_add,map_smul,map_smul,add_smul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
