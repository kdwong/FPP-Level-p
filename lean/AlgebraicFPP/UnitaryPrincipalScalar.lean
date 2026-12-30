import AlgebraicFPP.UnitaryInductionStage
import AlgebraicFPP.CentralScalarCounit
import ClassicalFPP.RightCohomologicalSubquotientCharacter

/-! Central Lie elements of the inducing Levi act by scalars on the principal series. -/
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

/-- A central element of the Levi which belongs to the inducing Borel
acts by a scalar throughout its principal series. -/
theorem principal_scalar (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z)
    (z : Q.borel) (hz : ∀ x : Q.levi, ⁅LieSubalgebra.inclusion Q.borel_le z,x⁆ = 0) :
    ∃ t : ℂ, ∀ v, Z.action (LieSubalgebra.inclusion Q.borel_le z) v = t • v := by
  obtain ⟨W,M,e,hw,⟨b,hb,hu⟩,he⟩ := hZ
  let H := LieSubalgebra.inclusion Q.borel_le z
  let U := Q.leviPairPresentation
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap U.injective
  have hk : Q.leviPair.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B) := by
    refine coaction_eq_tmul_one_of_tangent_zero U.separates hc Q.leviPair.adjoint H ?_
    intro D₀
    refine (U.adjoint_differential D₀ H).trans ?_
    rw [← lie_skew,show ⁅H,Q.leviPair.inclusion D₀⁆ = 0 from hz _,neg_zero]
  have hd : Q.splitLeviPair.adjoint.coact H = H ⊗ₜ[ℂ] (1 : D) := by
    letI := Q.leviPair.adjoint
    have h := Q.split_restriction.2
    change Q.splitLeviPair.adjoint = TauCeti.Comodule.Corestrict Q.cartanRestriction.toCoalgHom at h
    rw [h,TauCeti.Comodule.corestrict_coact_apply,hk,TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun d : D ↦ H ⊗ₜ[ℂ] d) (map_one Q.cartanRestriction)
  obtain ⟨t,ht⟩ : ∃ t : ℂ, ∀ w, W.action z w = t • w := ⟨_,hw.2.1 z⟩
  have hm := scalar_of_counit (LieSubalgebra.inclusion Q.borel_le) LinearMap.id M W b
    hb hu z hz hd t ht
  exact ⟨t,scalar_of_counit LieHom.id Q.cartanRestriction.toCoalgHom.toLinearMap
    Z M e he.1 he.2 H hz hk t hm⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
