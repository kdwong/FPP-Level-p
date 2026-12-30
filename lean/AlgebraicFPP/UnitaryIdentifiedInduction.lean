import AlgebraicFPP.UnitaryIdentifiedCharacters
import AlgebraicFPP.UnitaryInducedRealization
import AlgebraicFPP.InductionStageTransport
import AlgebraicFPP.UnitaryCompactConnected

/-! Identification of normalized coefficient modules and induced constituents. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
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

variable {B' D' : Type} [CommRing B'] [HopfAlgebra ℂ B'] [CommRing D'] [HopfAlgebra ℂ D']
  (Q' : C.BlockInductionCoordinates d B' D')

/-- A Lie isomorphism between inducing modules intertwines the
two normalized inflations through the given parabolic identification. -/
theorem identified_inflations (J : Representations.{0} Q.leviPair)
    (W : Representations.{0} Q'.leviPair)
    (e : J.V ≃ₗ[ℂ] W.V) (he : ∀ x v, e (J.action x v) =
      W.action (Q.identifyLevi Q' x) (e v)) :
    ∃ f : (Q.inflateBlock.obj J).V ≃ₗ[ℂ] (Q'.inflateBlock.obj W).V,
      ∀ x : Q.parabolic, ∀ y : Q'.parabolic, x.val = y.val → ∀ v,
        f ((Q.inflateBlock.obj J).action x v) = (Q'.inflateBlock.obj W).action y (f v) := by
  obtain ⟨a,ha,_⟩ := Q.inflateBlock_spec J
  obtain ⟨b,hb,_⟩ := Q'.inflateBlock_spec W
  let f := (a.symm.trans e).trans b
  have hf (v : J.V) : f (a v) = b (e v) := by simp [f]
  refine ⟨f,?_⟩
  intro x y h v
  obtain ⟨u,rfl⟩ := a.surjective v
  rw [ha,hf,hf,hb,map_add,map_smul,he,Q.projection_eq Q' x y h,
    Q.normalizing_trace_eq Q' x y h]

/-- The simple angular module determines all the subquotients of
its cohomological induction independently of the split coordinates. -/
theorem identified_induction
    {J : Representations.{0} Q.leviPair} {W : Representations.{0} Q'.leviPair}
    (hJ : J.IsIrreducible) (hW : W.IsIrreducible)
    (ha : Q.HasAngularLine 0 J.action) (hb : Q'.HasAngularLine 0 W.action)
    (hχ : Q.HasBlockCharacter 0 J.action) (hψ : Q'.HasBlockCharacter 0 W.action)
    {X : Representations.{0} P} (hs : Representations.IsSubquotient X (Q.induceBlock J)) :
    Representations.IsSubquotient X (Q'.induceBlock W) := by
  obtain ⟨e,he⟩ := Q.identified_angular_equiv Q' hJ hW ha hb hχ hψ
  obtain ⟨f,hf⟩ := Q.identified_inflations Q' J W e he
  have hk (x : ℂ ⊗[ℝ] A) : Q.restriction x = 0 ↔ Q'.restriction x = 0 := by
    change x ∈ RingHom.ker Q.restriction.toAlgHom.toRingHom ↔
      x ∈ RingHom.ker Q'.restriction.toAlgHom.toRingHom
    rw [Q.restriction_kernel,Q'.restriction_kernel]
  obtain ⟨b,hb'⟩ := Q.stage.same_quotient_cover Q'.stage Q.restriction_surjective
    Q'.restriction_surjective hk (Q'.parabolic_eq Q) Q'.connected
  exact Q.stage.transport_subquotient Q'.stage b hb'
    (CompactFactor.unitary_connected C.compact R.separates) Q'.connected
    d.inductionDegree (Q.inflateBlock.obj J) (Q'.inflateBlock.obj W) f hf hs

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
