import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import ClassicalFPP.PairTensor

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical

variable {A g W U : Type} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [R : P.Presentation]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable (S : ClassicalFPP.Representations.{0} P)
    (b : W →ₗ[ℂ] g) (j : U →ₗ[ℂ] S.V)

/-- The compact intertwiner sending Y ⊗ u to π(Y)j(u), with the
noncompact space regarded as a compact submodule of the Lie algebra. -/
def compactFibreAction (b : W →ₗ[ℂ] g) (j : U →ₗ[ℂ] S.V) : (W ⊗[ℂ] U) →ₗ[ℂ] S.V :=
  (TensorProduct.lift S.action.toLinearMap).comp (TensorProduct.map b j)

theorem compactFibreAction_tmul (w : W) (u : U) :
    compactFibreAction S b j (w ⊗ₜ[ℂ] u) = S.action (b w) (j u) := by
  rw [compactFibreAction, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  rfl

abbrev directionTensor (α : TauCeti.Comodule ℂ A W) (μ : TauCeti.Comodule ℂ A U) :
    TauCeti.Comodule ℂ A (W ⊗[ℂ] U) := by
  letI := α
  letI := μ
  exact tensor ℂ A W U

theorem compactFibreAction_equivariant
    (α : TauCeti.Comodule ℂ A W) (μ : TauCeti.Comodule ℂ A U)
    (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (hj : j.rTensor A ∘ₗ μ.coact = S.coact ∘ₗ j) :
    (compactFibreAction S b j).rTensor A ∘ₗ (directionTensor α μ).coact =
      S.coact ∘ₗ (compactFibreAction S b j) := by
  letI := α
  letI := μ
  letI := S.coaction
  letI := P.adjoint
  letI := tensor ℂ A W U
  letI := tensor ℂ A g S.V
  let m : TauCeti.Comodule.Hom ℂ A W g := ⟨b,hb⟩
  let n : TauCeti.Comodule.Hom ℂ A U S.V := ⟨j,hj⟩
  obtain ⟨f,hf⟩ := S.covariance
  unfold compactFibreAction
  rw [← hf]
  exact (f.comp (TauCeti.Comodule.Hom.tensorMap m n)).map_coact

/-- The compact term in the differentiated parabolic action. -/
theorem compactFibreAction_tangent (μ : TauCeti.Comodule ℂ A U)
    (hj : j.rTensor A ∘ₗ μ.coact = S.coact ∘ₗ j)
    (D : AlgebraicGroupLieAlgebra ℂ A) (u : U) :
    letI := μ
    S.action (P.inclusion D) (j u) =
      j (coactComponent (tangentFunctional A D) u) := by
  letI := μ
  letI := S.coaction
  let f : TauCeti.Comodule.Hom ℂ A U S.V := ⟨j,hj⟩
  exact (LinearMap.congr_fun (S.differential D) (j u)).trans (differential_natural D f u)

end ClassicalFPP.SectionThree
