import AlgebraicFPP.UnitaryNormalizedEmbedding
import AlgebraicFPP.UnitaryDiagonalCharacter

/-! The angular weight attached to a lowest compact multiplicity. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix TauCeti.Comodule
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

/-- The prescribed compact type can occur only in middle degree.
In that degree its multiplicity space embeds into the angular
character space of the unnormalized inducing representation. -/
theorem angular_embedding (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (hZ : Q.HasHeightScalar Z) (hU : Q.IsNormalizedInflation Z U) (n : ℕ) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    let Y := Q.stage.induced n U
    letI := τ.action
    letI := Y.coaction
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) Y.V →ₗ[ℂ] Z.V,
      Function.Injective f ∧ (n ≠ d.inductionDegree → ∀ q, f q = 0) ∧
      ∀ q (x : Q.levi), (∃ T, Q.leviPair.inclusion T = x) →
        Z.action x (f q) = d.angularTrace 0 (C.lie x.val) • f q := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  letI := τ.action
  letI := (Q.stage.induced n U).coaction
  obtain ⟨f,hf,h₀,hT,hd'⟩ := Q.normalized_embedding hc hd Z U hZ hU n
  obtain ⟨e,he,_⟩ := hU
  refine ⟨e.symm.toLinearMap.comp f,e.symm.injective.comp hf,?_,?_⟩
  · intro h q
    change e.symm (f q) = 0
    rw [h₀ h q,map_zero]
  intro q
  let v := e.symm (f q)
  have hv : e v = f q := e.apply_symm_apply _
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
  rw [Q.projection_tangent,Q.tangent_radical_trace T b ht,hv,hd' T b ht,
    map_add,map_smul,hv,add_smul] at h
  apply e.injective
  rw [map_smul,hv]
  exact (add_right_cancel h).symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
