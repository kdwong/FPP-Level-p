import AlgebraicFPP.UnitaryInflatedHeight
import AlgebraicFPP.UnitaryDiagonalCharacter
import AlgebraicFPP.UnitaryOrientedSplit
import AlgebraicFPP.UnitaryOrientationInduction

/-! Angular eigenvectors and their common grading under a change of orientation. -/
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
variable [FiniteDimensional ℂ g]

/-- Removing the nilradical determinant from an eigenvector of the
normalized coefficient recovers the angular character of the Levi. -/
theorem angular_of_inflated_vector
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (e : Z.V ≃ₗ[ℂ] U.V)
    (he : ∀ X v, U.action X (e v) =
      e (Z.action (Q.projection X) v + LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v))
    (u : U.V)
    (hT : ∀ T, ∃ z : ℂ, U.action (Q.parabolicPair.inclusion T) u = z • u)
    (hd : ∀ T (b : (I) → ℂ), C.lie (Q.ambientPair.inclusion T) = diagonal b →
      U.action (Q.parabolicPair.inclusion T) u =
        (d.angularTrace 0 (diagonal b) + d.radicalSum b) • u) :
    ∀ x : Q.levi, (∃ T, Q.leviPair.inclusion T = x) →
      Z.action x (e.symm u) = d.angularTrace 0 (C.lie x.val) • e.symm u := by
  let v := e.symm u
  have hv : e v = u := e.apply_symm_apply u
  apply Q.angular_of_diagonal Z.action v
  · intro T
    obtain ⟨z,hz⟩ := hT T
    let r := LinearMap.trace ℂ Q.radical (Q.radicalAction (Q.parabolicPair.inclusion T))
    refine ⟨z-r,?_⟩
    have h := he (Q.parabolicPair.inclusion T) v
    rw [Q.projection_tangent,hv,hz,map_add,map_smul,hv] at h
    apply e.injective
    rw [sub_smul,map_sub,map_smul,map_smul,hv]
    exact eq_sub_iff_add_eq.mpr h.symm
  intro T b ht
  have h := he (Q.parabolicPair.inclusion T) v
  rw [Q.projection_tangent,Q.tangent_radical_trace T b ht,hv,hd T b ht,
    map_add,map_smul,hv,add_smul] at h
  apply e.injective
  rw [map_smul,hv]
  exact (add_right_cancel h).symm

/-- Both descriptions of the principal series give the same scalar
on the centre defining the parabolic. -/
theorem oriented_height (hd : d.IsValid) (s t : Fin d.length → Bool)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z)
    (H : AlgebraicGroupLieAlgebra ℂ B) (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d) :
    (d.orient t).angularTrace 0 (heightMatrix d) =
      (d.orient s).angularTrace 0 (heightMatrix d) := by
  have hz (b : Fin d.length → Bool) : (Q.withOrientations b).HasHeightScalar Z :=
    (Q.withOrientations b).principal_height (d.orient_valid hd b) Z
      (Q.principal_withOrientations b Z hZ)
  obtain ⟨v,hv,_⟩ := Q.principal_angular_line hd Z hZ
  apply smul_left_injective ℂ hv
  exact (hz t H hH v).symm.trans (hz s H hH v)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
