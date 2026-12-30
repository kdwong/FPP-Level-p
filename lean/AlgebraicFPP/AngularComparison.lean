import AlgebraicFPP.AngularReciprocity
import AlgebraicFPP.AngularFamily
import AlgebraicFPP.AngularOpposition
import AlgebraicFPP.CartanSplitExchange

/-! Generic normalized exchange from the rank-one angular equations. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4600
set_option maxHeartbeats 845000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular



attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L)

local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

local notation "u" => N.parabolicData.compact.coordinate.toAlgHom

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (h : CartanEquivariant P) (Y : g₀) (hy : P.theta Y = -Y)
  (hq : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
  (C : PositiveCartan (ℂ ⊗[ℝ] g₀)) (v : Module.Dual ℂ a →ₗ[ℂ] Module.Dual ℂ C.h)

local notation "I" μ:max => ((N.parameterFunctor (S.character μ) P.preservesBracket).obj Z)

/-- Cartan twisting at the negative parameter represents the
opposite chamber at the positive parameter. The changes of chamber
therefore give actual isomorphisms of ordinary inductions. -/
theorem generic_cartan_twist (hZ : ∀ X z, Z.action X z = 0) (hB : AlgebraicPointsSeparate B)
    (hs : ∀ X : C.h, (θ) X.val = -X.val)
    (hg : AngularRoots C P.pairCoordinates (u) (θ)) (hv : Varies C v)
    (hc : ∀ μ, ParabolicCharacter C C.positiveElement (q).incl
      (N.inducingScalar (S.character μ)) (v μ + C.rho)) :
    Generic (fun μ ↦ Nonempty ((I μ) ≅ twisted h (I (-μ)))) := by
  apply (opposite_chamber C P.pairCoordinates (u) Z.coaction v hg hv).mono
  intro μ hm
  have hp := N.represents_chamber (S.character μ) Z C C.positiveElement (v μ + C.rho)
    (S.compact_trivial μ) hZ hB (hc μ)
  have hn := N.represents_twisted_chamber (S.character (-μ)) Z C C.positiveElement
    (v (-μ) + C.rho) (S.compact_trivial (-μ)) hZ hB (hc (-μ)) h hs
  have hn' : -(v (-μ) + C.rho) = v μ - C.rho := by rw [map_neg, neg_add, neg_neg, sub_eq_add_neg]
  rw [hn'] at hn
  exact hm.iso hp hn

/-- The only excluded parameters lie on the hyperplanes from the
angular eigenvalue equations. -/
theorem regular_exchange_of_angular (hZ : ∀ X z, Z.action X z = 0)
    (hB : AlgebraicPointsSeparate B) (hs : ∀ X : C.h, (θ) X.val = -X.val)
    (hg : AngularRoots C P.pairCoordinates (u) (θ)) (hv : Varies C v)
    (hc : ∀ μ, ParabolicCharacter C C.positiveElement (q).incl
      (N.inducingScalar (S.character μ)) (v μ + C.rho)) :
    N.HasRegularExchange Z S h Y hy hq := by
  apply twoChamber_regular (N.splitOppositePair Z S h Y hy hq)
  apply (N.generic_cartan_twist Z S h C v hZ hB hs hg hv hc).mono
  intro μ hm
  obtain ⟨e⟩ := hm
  obtain ⟨f⟩ := N.splitOpposite_iso Z S h Y hy hq μ
  exact ⟨e ≪≫ f⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
