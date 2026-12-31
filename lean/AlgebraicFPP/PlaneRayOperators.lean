import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientedFamily

/-! Comparison of the long operator in the chamber adjacent to the moving ray. -/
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
variable {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ} (G : PlaneFlags P M U r)

local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)
local notation "mod₀" => G.member Z ν ξ
local notation "ev₀" => G.eval Z ν ξ

/-- The consequences of the integral, the angular parameter and
the compact calculations on the entire ray, in a fixed order. -/
structure RayOperators (a : Grade r) (j : Fin r) (D : CompactWeightData P) (μ τ : CompactType A)
    (hf : FiniteTypeMultiplicities Z.coaction) (L : AlgebraicKnappSteinFamily (mod₀)) where
  root : OnRelativeRoots id (par) L (ev₀)
  wall : PlaneComparisons l j (I₀) (((G.compactPictures Z ν ξ hf).coordinates
        (κ := K.complexPoints) (δ := typeAt K.complexPoints τ) (fun d ↦
          finite_at_compact_points K ((mod₀) origin d) (G.finite Z ν ξ hf origin d) τ)).operators
            (e := par) L root.forward)
  N : TemperedStage (P := P) (fun u ↦ (mod₀) u a) (fun u ↦ (ev₀) u a)
  hn : N.N.MeetsCompact
  hstage : ∀ u d, ∀ hd : Dominant (par u) d, Sorts x (I₀) u d a →
      ∃ O : N.OtherOrder ((mod₀) u d), ∀ (V : Representations.{0} N.M)
        (i : V ⟶ N.Z) (p : N.Z ⟶ V),
        V.IsIrreducible → i ≫ p = 𝟙 V →
        D.IsLowest (O.induction.obj V).coaction μ →
        O.Restricts i p (L.operator u d a (root.forward u d a (hd.forward a))) ∧
        O.PositiveRestriction i D (L.operator u d (SignedOrder.opposite d)
          (root.forward u _ _ (hd.forward _)))

#print axioms RayOperators
end PlaneFlags
end ClassicalFPP.SectionSeven
