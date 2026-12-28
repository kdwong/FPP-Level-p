import ClassicalFPP.OppositeInducedLeviPieces
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.InvariantEnvelopingProjection

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "d" => EnvelopingCoaction.comodule Q.ambientPair.adjoint Q.ambient_preservesBracket

private theorem radicalEnvelopingPositive_lieAction_mem (n : ℕ)
    (t : AlgebraicGroupLieAlgebra ℂ B) (v : U) (hv : v ∈ Q.radicalEnvelopingPositive n) :
    letI := d
    lieAction U t v ∈ Q.radicalEnvelopingPositive n := by
  letI := d
  have h := EnvelopingCoaction.differential_adjoint Q.ambientPair.adjoint
    Q.ambient_preservesBracket t (Q.ambientPair.inclusion t) (Q.ambient_adjoint_differential t) v
  have ht := DFunLike.congr_fun Q.levi_inclusion t
  change lieAction U t v = ⁅ι (Q.ambientPair.inclusion t), v⁆ at h
  rw [h, ← ht]
  exact Q.lie_radicalEnvelopingPositive_mem n (Q.leviPair.inclusion t) hv

/-- The bounded space of positive radical words is a rational
subcomodule of the actual enveloping algebra. -/
def radicalEnvelopingPositiveSubcomodule (n : ℕ) :
    letI := d
    TauCeti.Subcomodule ℂ B U := by
  letI := d
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  exact lieStableSubcomoduleOfConnected hB hc (Q.radicalEnvelopingPositive n)
    (Q.radicalEnvelopingPositive_lieAction_mem n)

abbrev radicalEnvelopingPositiveCoaction (n : ℕ) :
    TauCeti.Comodule ℂ B (Q.radicalEnvelopingPositive n) :=
  letI := d
  (Q.radicalEnvelopingPositiveSubcomodule hB hc n).instComodule

/-- Differentiation recovers the adjoint Levi action on bounded words. -/
theorem radicalEnvelopingPositiveCoaction_differential (n : ℕ)
    (t : AlgebraicGroupLieAlgebra ℂ B) (v : Q.radicalEnvelopingPositive n) :
    letI := Q.radicalEnvelopingPositiveCoaction hB hc n
    lieAction (Q.radicalEnvelopingPositive n) t v =
      Q.radicalEnvelopingPositiveAction n (Q.leviPair.inclusion t) v := by
  letI := d
  let S := Q.radicalEnvelopingPositiveSubcomodule hB hc n
  letI := S.instComodule
  let v₀ : S := v
  apply Subtype.ext
  have h := differential_natural t S.subtype v₀
  change lieAction U t v.val = (lieAction S t v₀).val at h
  have he := EnvelopingCoaction.differential_adjoint Q.ambientPair.adjoint
    Q.ambient_preservesBracket t (Q.ambientPair.inclusion t) (Q.ambient_adjoint_differential t) v.val
  change lieAction U t v.val = ⁅ι (Q.ambientPair.inclusion t), v.val⁆ at he
  have ht := DFunLike.congr_fun Q.levi_inclusion t
  change Q.l.incl (Q.leviPair.inclusion t) = Q.ambientPair.inclusion t at ht
  rw [← ht] at he
  exact h.symm.trans he

/-- Multiplication of bounded positive radical words on the inducing
coefficient is equivariant for the rational compact Levi action. -/
theorem radicalEnvelopingPositiveToInduced_colinear (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    letI := Q.radicalEnvelopingPositiveCoaction hB hc n
    letI := Z.coaction
    letI := tensor ℂ B (Q.radicalEnvelopingPositive n) Z.V
    let O := Q.oppositeInducedPair Z
    let f := Q.radicalEnvelopingPositiveToInduced Z.action n
    f.rTensor B ∘ₗ (coact (R := ℂ) (C := B)) = O.coact.comp f := by
  let E := Q.radicalEnvelopingPositive n
  let O := Q.oppositeInducedPair Z
  let f := Q.radicalEnvelopingPositiveToInduced Z.action n
  letI := Q.radicalEnvelopingPositiveCoaction hB hc n
  letI := Z.coaction
  letI : TauCeti.Comodule ℂ B O.V := O.coaction
  letI := tensor ℂ B E Z.V
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  let f₀ : E ⊗[ℂ] Z.V →ₗ[ℂ] O.V := f
  refine colinear_of_lieIntertwining_of_connected hB hc f₀ ?_
  intro t v
  let x := Q.leviPair.inclusion t
  have h (w : E ⊗[ℂ] Z.V) : lieAction (E ⊗[ℂ] Z.V) t w =
      Q.radicalEnvelopingPositiveTensorAction Z.action n x w := by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a z =>
      rw [Q.radicalEnvelopingPositiveTensorAction_tmul, ← Q.radicalEnvelopingPositiveCoaction_differential,
        show Z.action x z = lieAction Z.V t z from LinearMap.congr_fun (Z.differential t) z]
      exact differential_tensor t a z
  rw [h]
  refine (Q.radicalEnvelopingPositiveToInduced_intertwines Z.action n x v).trans ?_
  have hO := LinearMap.congr_fun (O.differential t) (f v)
  change ι (Q.ambientPair.inclusion t) • f v = lieAction O.V t (f v) at hO
  rw [← DFunLike.congr_fun Q.levi_inclusion t] at hO
  exact hO

end ClassicalFPP.ProperThetaStableParabolic
