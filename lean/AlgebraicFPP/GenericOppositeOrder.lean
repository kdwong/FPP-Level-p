import AlgebraicFPP.GenericOrderIso
import AlgebraicFPP.CartanSplitExchange
import AlgebraicFPP.RealParabolicParts

/-! Generic order of a parabolic and its opposite, including singular
parameters and nonminimal real parabolics. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule ClassicalFPP.ABPTV
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5000
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L) (K : CompactRealization A₀)

local notation "q" => N.parabolicData.parabolic
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  (S : SplitData N a) (ν : Module.Dual ℂ a)

local notation "M" μ:max => (I (S.character μ))

open ClassicalFPP.SectionSeven

variable (h : CartanEquivariant P) (Y : g₀) (hy : P.theta Y = -Y)
  (hq : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))

local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] Y

open ClassicalFPP.SectionThree

include K in
/-- The regular Cartan comparison supplies the affine families and
the infinite set of common regular points required in Section 3. -/
theorem genericOrder_of_cartan_comparison
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ X : q, X.val ∈ P.k → X ∈ N.parabolicData.parabolicPair.inclusion.range)
    (he : N.HasRegularCartanComparison Z S ν h) :
    GenericOrder (M ν) (twisted h (M (-ν))) := by
  obtain ⟨z,hz⟩ := he
  exact ⟨_,_,N.split_affine_motion Z K S ν hspan hinter z,
    (N.split_affine_motion Z K S (-ν) hspan hinter (-z)).cartan h,hz⟩

include K in
/-- Generic exchange for a fixed grading suffices for every member
of the opposite ordering, independently of regularity at that point. -/
theorem genericOrder_opposite
    (hinter : ∀ X : q, X.val ∈ P.k → X ∈ N.parabolicData.parabolicPair.inclusion.range)
    (he : N.HasRegularExchange Z S h Y hy hq) :
    GenericOrder (M ν) (N.splitOpposite Z S h Y hy hq ν) := by
  have hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
    rw [hq]
    exact P.real_parabolic_sup_compact Y hy
  have hc := N.regular_cartan_comparison_of_exchange Z S ν h Y hy hq he
  have go := N.genericOrder_of_cartan_comparison Z K S ν h hspan hinter hc
  obtain ⟨e⟩ := N.splitOpposite_iso Z S h Y hy hq ν
  exact go.congr (Iso.refl _) e

include K in
/-- In particular the change of order holds at all parameters of
the nonnegative ray, including the origin and all reducible parameters. -/
theorem genericOrder_opposite_ray (ξ : Module.Dual ℂ a)
    (hinter : ∀ X : q, X.val ∈ P.k → X ∈ N.parabolicData.parabolicPair.inclusion.range)
    (he : N.HasRegularExchange Z S h Y hy hq)
    (t : Set.Ici (0 : ℝ)) :
    GenericOrder (M (ν + (t.val : ℂ) • ξ))
      (N.splitOpposite Z S h Y hy hq (ν + (t.val : ℂ) • ξ)) :=
  N.genericOrder_opposite Z K S _ h Y hy hq hinter he

end ClassicalFPP.OrdinaryInduction.NormalizedData
