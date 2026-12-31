import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags
import AlgebraicFPP.OrientedEigenfunctional
import AlgebraicFPP.RealAdjointWeight

/-! The shift at a wall is real, since its covector is real on the
real Lie algebra and vanishes on the compact Lie algebra. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace PlaneFlags
variable [PreconnectedSpace K.K] (F : PlaneFlags P M U r) (a : Grade r)
local notation "p" => (F.flag a).parabolicData.parabolic
local notation "proj" => (F.flag a).parabolicData.projection


include K in
theorem inducing
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective (proj))
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g)) (hr : ∀ z, ζ (complexificationConjugation g z) = conj (ζ z))
    (hk : ∀ z : P.k, ζ z.val = 0)
    (hζ : ∀ z : p, ζ z.val = ξ ((F.split a).projection z))
    (H : PositiveCartan (ℂ ⊗[ℝ] g)) (hH : P.StableCartan H)
    (hh : H.h ≤ p) (hn : positiveRootSubalgebra H.h H.positiveElement ≤ p)
    (η : Dual ℂ H.h) (f : Dual ℂ Z.V) (h₀ : f ≠ 0)
    (he : ∀ z : H.h, ∀ v,
      f (Z.action (proj (LieSubalgebra.inclusion hh z)) v) = η z * f v)
    (hz : ∀ z : positiveRootSubalgebra H.h H.positiveElement, ∀ v,
      f (Z.action (proj (LieSubalgebra.inclusion hn z)) v) = 0)
    {Y : Representations.{0} P.pairCoordinates} (hY : Y.IsIrreducible)
    (hχ : H.HasRealInfinitesimalCharacter Y.action)
    (hsub : IsSubquotient Y (F.member Z ν ξ origin a)) :
    Nonempty (InducingWeight (F.flag a) Z (F.split a) ν ξ) := by
  have ht : ξ.comp ((F.split a).projection.comp (LieSubalgebra.inclusion hh).toLinearMap) =
      ζ.comp H.h.incl.toLinearMap := LinearMap.ext fun z ↦ (hζ (LieSubalgebra.inclusion hh z)).symm
  have ha := P.real_restriction_of_compact_zero H hH ζ hr hk
  rw [← ht] at ha
  have hb : splitLine (F.flag a) (F.split a) ν ξ (origin.val : ℂ) =
      (F.split a).character ν := by
    change (F.split a).character (ν + ((0 : ℝ) : ℂ) • ξ) = _
    rw [Complex.ofReal_zero,zero_smul,add_zero]
  refine InducingWeight.of_initial_functional (F.flag a) Z K.complexPoints (F.split a) ν ξ
    K.separating K.regular hZ hproj (F.span a) H hh hn ha η f h₀ he hz hY hχ ?_
  rw [← hb]
  exact hsub

#print axioms inducing
end PlaneFlags
end ClassicalFPP.SectionSeven
