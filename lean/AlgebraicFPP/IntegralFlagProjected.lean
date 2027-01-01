import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCompact

/-! Postcomposition with the selected long operator on the common compact realization. -/
noncomputable section
open CategoryTheory Representation Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

set_option quotPrecheck false
open SectionSix
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
variable {A g F K : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [Group K] [AddCommGroup F] [Module ℂ F]
  {P : GKCoordinates A g} [P.Presentation]
  {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} {δ : Representation ℂ K F}
  {S : Ray → Grade R.blockNumber → Representations.{0} P}
variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {ev : ∀ t a, (S t a).V →ₗ[ℂ] E}

namespace CompactIdentifications
open Representations

variable (U : CompactIdentifications ev)
  (hfin : ∀ a, FiniteDimensional ℂ
    (δ.IntertwiningMap ((pointRepresentation (S origin a).coaction).comp κ)))

local notation "D" => U.coordinates (κ := κ) (δ := δ) hfin
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)


variable {a : Grade R.blockNumber} (B : AlgebraicKnappSteinFamily S)
  (reg : ∀ t p q, Forward (line R.exponents (R.movingBlocks I) t) p q → B.regular t p q)
local notation "par" => line R.exponents (R.movingBlocks I)
local notation "T" => (D).operators (e := par) B reg

theorem ordered_at (hs : Refines a R.exponents (R.movingBlocks I))
    (π : ∀ t, S t a ⟶ S t a)
    (hπ : ∀ t v, linearMap (π origin) (U.j t a v) = U.j t a (linearMap (π t) v))
    (h : B.CompactInvariantOfCrossedParameters (fun q ↦ w q.val)
      (fun t ↦ w (par t)) ev)
    {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
    (hw : IntegralDatum.WallActions (I := I) α ρ δ (T)) :
    Nonempty (R.OrderedColumnFactors I α ρ δ
      ((pointRepresentation (S origin a).coaction).comp κ)
      ((pointRepresentation (S origin (opposite a)).coaction).comp κ)
      (fun t ↦ U.inPicture κ (t := t) (a := a) (b := opposite a)
        (π t ≫ B.operator t a (opposite a) (reg t _ _ (hs.forward _ t.property _))))) := by
  let p := compactMultiplicityMap κ δ (π origin)
  refine hw.ordered (U.constant_crossings hfin B reg h) hs p _
    (fun _ ↦ LinearEquiv.refl ℂ _) (fun _ ↦ LinearEquiv.refl ℂ _) ?_
  intro t
  have hp : (D).transition (π t) = p :=
    U.transition_origin hfin t a a (π t) (π origin) (hπ t)
  let f := B.operator t a (opposite a) (reg t _ _ (hs.forward _ t.property _))
  have he := U.transition_in_picture hfin (t := t) (a := a) (b := opposite a) (π t ≫ f)
  rw [(D).transition_comp, hp] at he
  exact he.symm

#print axioms ordered_at
end CompactIdentifications
end ClassicalFPP.SectionSeven.SignedOrder
