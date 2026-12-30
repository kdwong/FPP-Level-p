import AlgebraicFPP.CartanConjugateInduction
import AlgebraicFPP.OrdinaryFlagGeometry
import ClassicalFPP.SplitAdjointParabolic

/-! Normalized ordinary induction from the opposite real parabolic. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5200
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable (h : CartanEquivariant P)

include h in
/-- The Cartan involution fixes the inducing compact group in the
sense of its inclusion and adjoint coaction. -/
theorem cartan_fixed_inducing_compact
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {P₁ : GKCoordinates B (g)} (r : GKCoordinates.CompactRestriction P.pairCoordinates P₁) :
    SRV.FixedInducingCompact r (θ) := by
  refine ⟨?_, ?_⟩
  · intro t
    have ht := DFunLike.congr_fun r.inclusion_eq t
    change P₁.inclusion t = P.pairCoordinates.inclusion (r.tangent t) at ht
    rw [ht]
    exact SectionSix.cartan_fixes_inclusion P (r.tangent t)
  · let a := (θ).toLinearEquiv.toLinearMap
    have hc : (a.rTensor (ℂ ⊗[ℝ] A₀)).comp P.pairCoordinates.adjoint.coact =
        P.pairCoordinates.adjoint.coact.comp a := h
    let f := r.coordinate.toCoalgHom.toLinearMap
    have he : (a.rTensor B).comp (f.lTensor (g)) =
        (f.lTensor (g)).comp (a.rTensor (ℂ ⊗[ℝ] A₀)) := by
      change (TensorProduct.map a LinearMap.id).comp (TensorProduct.map LinearMap.id f) =
        (TensorProduct.map LinearMap.id f).comp (TensorProduct.map a LinearMap.id)
      simp only [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    change (a.rTensor B).comp P₁.adjoint.coact = P₁.adjoint.coact.comp a
    rw [r.adjoint_eq, ← LinearMap.comp_assoc, he, LinearMap.comp_assoc, hc,
      LinearMap.comp_assoc]

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "q" => N.parabolicData.parabolic
local notation "S" => (N.parameterFunctor χ P.preservesBracket).obj Z
local notation "ev" => N.parameterEvaluation P.preservesBracket χ Z
variable (H : ℂ ⊗[ℝ] g₀) (hH : complexificationLieEquiv P.theta H = -H)
    (hN : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H)

local notation "q'" => nonnegativeAdjointSubalgebra (-H)

/-- On a grading reversed by the Cartan involution, the nonnegative
algebra for the negative grading maps to the original parabolic. -/
def cartanOppositeEquiv : (q') ≃ₗ⁅ℂ⁆ (q) :=
  (θ).ofSubalgebras (q') (q) (by
    rw [map_nonnegativeAdjoint_eq, map_neg, hH, neg_neg, hN])

theorem cartanOppositeEquiv_apply (x : q') :
    (θ) x.val = (N.cartanOppositeEquiv H hH hN x).val := rfl

/-- The normalized opposite datum, retaining the old coefficient
pair as codomain of the transported Levi projection. -/
def cartanOpposite : NormalizedData P.pairCoordinates L :=
  let hfix := cartan_fixed_inducing_compact h N.parabolicData.compact
  N.conjugateParabolic (q') (N.cartanOppositeEquiv H hH hN) (θ)
    (SectionSix.parabolic_complexTheta_involutive (P := P)) (N.cartanOppositeEquiv_apply H hH hN)
    hfix.inclusion hfix.adjoint

/-- The original character transported by the Cartan involution. -/
def cartanOppositeCharacter :
    PairCharacter (cartanOpposite h N H hH hN).parabolicData.parabolicPair :=
  N.conjugateParameter (q') (N.cartanOppositeEquiv H hH hN) χ

/-- The isomorphism of the twisted module with induction from the
opposite parabolic identifies evaluation at the identity. This
requires no compact element implementing the Cartan involution. -/
theorem exists_cartanOpposite_iso (hχ : (χ.value : B) = 1) :
    let N' := cartanOpposite h N H hH hN
    let χ' := cartanOppositeCharacter h N χ H hH hN
    ∃ E : twisted h (S) ≅ ((N'.parameterFunctor χ' P.preservesBracket).obj Z),
      (N'.parameterEvaluation P.preservesBracket χ' Z).comp (Representations.linearMap E.hom) =
        (ev) := by
  intro N' χ'
  exact twisted_parameterIso_of_conjugate_data h N χ Z N' χ'
    (N.cartanOppositeEquiv H hH hN) (N.cartanOppositeEquiv_apply H hH hN)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) hχ hχ

end ClassicalFPP.OrdinaryInduction.NormalizedData
