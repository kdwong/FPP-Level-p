import AlgebraicFPP.UnitaryAngularEmbedding
import AlgebraicFPP.UnitaryInducedRealization
import AlgebraicFPP.CompactEigenLift
import AlgebraicFPP.SubquotientOccurrence

/-! A necessary angular character for a prescribed compact type. -/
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


variable {Q}

/-- The indicated lowest compact type in any subquotient of
cohomological induction forces the angular character on the inducing
representation. Only occurrence is required. -/
theorem block_occurrence_angular (Q : C.BlockInductionCoordinates d B D)
    (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.HasHeightScalar Z)
    {X : Representations.{0} P} (hs : Representations.IsSubquotient X (Q.induceBlock Z))
    (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs X.coaction) :
    ∃ v : Z.V, v ≠ 0 ∧
      Z.CompactEigen (fun x ↦ d.angularTrace 0 (C.lie x.val)) v := by
  letI := R.pair.finite
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  letI := τ.action
  letI := (Q.induceBlock Z).coaction
  have h : Langlands.HarishChandra.GK.IsSubquotient X (Q.induceBlock Z) := by
    obtain ⟨N,i,q,hi,hq⟩ := hs
    exact ⟨N,i,q,mono_of_injective i hi,epi_of_surjective q hq⟩
  obtain ⟨a,ha⟩ := ABPTV.occurs_of_gk_subquotient R R.linearReductivity h τ ho
  obtain ⟨f,hf,_,hw⟩ := Q.angular_embedding hc hd Z _ hZ (Q.inflateBlock_spec Z)
    d.inductionDegree
  refine ⟨f a,fun e ↦ ha ?_,hw a⟩
  have e' := hf (e.trans (map_zero f).symm)
  subst a
  rfl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
