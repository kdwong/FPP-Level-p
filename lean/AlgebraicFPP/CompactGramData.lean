import AlgebraicFPP.CompactGramReflection
import AlgebraicFPP.ConnectedSubpair
import ClassicalFPP.CartanEigenspaces

/-! Weight data of a compact Cartan defined over the real form. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
open scoped ComplexConjugate
open LieModule
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (h : LieSubalgebra ℂ P.k)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (𝔤)
local notation "σ" => complexificationConjugation g
local notation "W" => Module.Dual ℂ h

variable (hr : ∀ x : h, ∃ y : h, y.val.val = complexificationConjugation g x.val.val)

open SectionSix

variable [P.pairCoordinates.Presentation]
  (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hconn : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)

include hp hconn in
theorem noncompact_space :
    letI := P.adjoint
    ∃ M : TauCeti.Subcomodule ℂ (B) (𝔤), M.toSubmodule = P.p := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (B)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI := P.adjoint
  refine ⟨lieStableSubcomoduleOfConnected hp hconn P.p ?_,rfl⟩
  intro D x hx
  change TauCeti.Comodule.coactComponent (tangentFunctional (B) D) x ∈ P.p
  have hi : P.inclusion D ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨D,rfl⟩
  rw [P.adjoint_differential,cartan_noncompact_iff_complexTheta_neg (P := P),
    LieEquiv.map_lie,P.complexificationTheta_fixed hi,P.complexificationTheta_neg hx]
  exact lie_neg (P.inclusion D) x

variable [h.IsCartanSubalgebra]

/-- Compact root triples for which the normalized coroot is imaginary
with respect to the compact real form. -/
def ImaginaryTriples : Prop :=
  ∀ a : h.root, ∃ (c : h) (X Y : P.k), a.val c = 2 ∧ σ c.val.val = -c.val.val ∧
    ⁅X,Y⁆ = c.val ∧ (∀ T : h, ⁅T.val,X⁆ = a.val T • X) ∧
    (∀ T : h, ⁅T.val,Y⁆ = -a.val T • Y)

include hr hp hconn in
/-- Construction of compact weight data with its intrinsic Killing norm.
The Cartan subalgebra and the regular element are unchanged. -/
theorem compact_data (u : h) (hu : ∀ a : h.root, (a.val u).re ≠ 0)
    (ht : ImaginaryTriples h) :
    ∃ D : CompactWeightData P, D.h = h ∧ D.positiveElement.val = u.val ∧ D.HasKillingNorm := by
  choose c X Y hc hi hb hx hy using (show ∀ a : h.root, ∃ (c : h) (X Y : P.k),
      a.val c = 2 ∧ σ c.val.val = -c.val.val ∧ ⁅X,Y⁆ = c.val ∧
      (∀ T : h, ⁅T.val,X⁆ = a.val T • X) ∧ (∀ T : h, ⁅T.val,Y⁆ = -a.val T • Y) from ht)
  have he (a : h.root) : X a ∈ rootSpace h (a.val : h → ℂ) := by
    apply weightSpace_le_genWeightSpace
    rw [mem_weightSpace]
    exact hx a
  have hf (a : h.root) : Y a ∈ rootSpace h (fun T ↦ -a.val T) := by
    apply weightSpace_le_genWeightSpace
    rw [mem_weightSpace]
    exact hy a
  letI := P.adjoint
  obtain ⟨M,hM⟩ := noncompact_space (P := P) hp hconn
  let D : CompactWeightData P :=
    { h := h
      positiveElement := u
      regular := hu
      coroot := c
      coroot_normalized := hc
      coroot_bracket := fun a ↦ ⟨⟨X a,he a⟩,⟨Y a,hf a⟩,hb a⟩
      weightForm := metric h hr
      symmetric := metric_symmetric h hr
      positive := metric_positive h hr
      reflection_invariant := fun a ↦ metric_reflection h hr a.val.toLinear (c a) (hc a)
        (hi a) (gram_coroot h hr a.val.toLinear (c a) (hc a) (X a) (Y a) (hb a) (hx a))
      noncompact := M
      noncompact_carrier := hM }
  refine ⟨D,rfl,rfl,hr,1,one_pos,fun μ ↦ ⟨representative h hr μ,representative_eq h hr μ,?_⟩⟩
  rw [neg_one_mul]
  exact metric_eq h hr μ μ

end ClassicalFPP.CompactFactor
