import AlgebraicFPP.UnitaryNormalizedInflation
import AlgebraicFPP.UnitaryInductionStage
import AlgebraicFPP.UnitaryBlockConnected
import AlgebraicFPP.InductionStageComparison

/-! The unitary block induction functors and their defining properties. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- Normalized inflation in fixed unitary block coordinates. -/
abbrev inflateBlock : Representations.{0} Q.leviPair ⥤ Representations.{0} Q.parabolicPair :=
  (Q.relativeData Q.connected).normalizedInflationFunctor

/-- Induction in the prescribed degree from a specified Levi representation. -/
abbrev induceBlock (Z : Representations.{0} Q.leviPair) : Representations.{0} P :=
  Q.stage.induced d.inductionDegree (Q.inflateBlock.obj Z)

theorem inflateBlock_spec (Z : Representations.{0} Q.leviPair) :
    Q.IsNormalizedInflation Z (Q.inflateBlock.obj Z) :=
  Q.normalized_inflation Q.connected Z

theorem inflateBlock_iso (Z : Representations.{0} Q.leviPair)
    (U : Representations.{0} Q.parabolicPair) (hU : Q.IsNormalizedInflation Z U) :
    Nonempty (U ≅ Q.inflateBlock.obj Z) := by
  let V := Q.inflateBlock.obj Z
  obtain ⟨e,he,ce⟩ := hU
  obtain ⟨e',he',ce'⟩ := Q.inflateBlock_spec Z
  let E := e.symm.trans e'
  have hE (v : Z.V) : E (e v) = e' v := by simp [E]
  have hEL : E.toLinearMap.comp e.toLinearMap = e'.toLinearMap := LinearMap.ext hE
  refine ⟨Representations.isoOfLinearEquiv E ⟨?_,?_⟩⟩
  · intro x u
    obtain ⟨v,rfl⟩ := e.surjective u
    change E (U.action x (e v)) = V.action x (E (e v))
    rw [he,hE,hE,he']
  apply LinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := e.surjective u
  have h := LinearMap.congr_fun ce v
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at h
  change V.coact (E (e v)) = TensorProduct.map E.toLinearMap LinearMap.id (U.coact (e v))
  rw [hE,h,TensorProduct.map_map,hEL,LinearMap.id_comp]
  exact LinearMap.congr_fun ce' v

/-- Every realization of the indicated cohomological induction is
isomorphic to the one obtained from the fixed functors. -/
theorem induceBlock_iso {Z : Representations.{0} Q.leviPair} {Y : Representations.{0} P}
    (hY : Q.IsCohomologicallyInduced Z Y) : Nonempty (Y ≅ Q.induceBlock Z) := by
  obtain ⟨U,M,hU,hM,hY⟩ := hY
  obtain ⟨e⟩ := Q.inflateBlock_iso Z U hU
  exact Q.stage.induced_iso hM hY e

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
