import AlgebraicFPP.RealParabolicParts
import AlgebraicFPP.CartanSplitExchange
import AlgebraicFPP.SplitOrdinaryPairing

/-! The compact real form on a selected simple constituent of a real standard module. -/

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
local notation "π₀" => N.parabolicData.projection
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  (S : SplitData N a) (ν : Module.Dual ℂ a)

local notation "M" μ:max => (I (S.character μ))

open ClassicalFPP.SectionSeven

variable (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)
local notation "Xc" X:max => ABPTV.inCoordinates (P := P.pairCoordinates) R X

include K hr in
/-- The compact real form pairing on a simple constituent is obtained
from the positive form on the coefficient, the real split character,
the generic exchange operators and multiplicity one. The grading may
vanish and the parameter may be singular. -/
theorem compactRealFormPairing_of_split_induction
    (Y : g₀) (hy : P.theta Y = -Y)
    (hq : (q) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (hinter : ∀ U : q, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hsurj : Function.Surjective (π₀))
    (hl : ∀ U, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l U) = 0)
    (hν : ∀ (U : q) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → (ν (S.projection U)).im = 0)
    (hZ : Z.CompactAdmissible)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (hskew : ∀ (U : q) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → ∀ x y,
      b (Z.action (π₀ U) x) y + b x (Z.action (π₀ U) y) = 0)
    (he : N.HasRegularExchange Z S h Y hy hq)
    (X : HC.{0} R.pair) (hi : Simple X)
    (hx : Representations.IsSubquotient (Xc X) (M ν))
    (δ : CompactType A₀) (ho : δ.Occurs (Xc X).coaction)
    (hm : CartanPair.InducingMultiplicityOne L N.parabolicData.compact.coordinate Z δ.action) :
    HasCompactRealFormPairing (P := P) X := by
  obtain ⟨hspan, ⟨t⟩, hq'⟩ := P.real_parabolic_trace_data Y hy hr (q) hq
  have hp := N.split_opposite_pairing Z K S ν hr hspan hinter t hsurj hl hq'
    b hs hb (parabolic_action_skew («q» := (q))
      (Z.action.toLinearMap.comp (π₀).toLinearMap) b hskew)
    (parabolic_character_conjugate («q» := (q)) (ν.comp S.projection) hν)
  have hv := N.regular_cartan_comparison_of_exchange Z S ν h Y hy hq he
  exact N.compactRealFormPairing_of_ordinary Z K S ν hr h
    hspan hinter X hi hZ hx δ ho hm hp hv

end ClassicalFPP.OrdinaryInduction.NormalizedData
