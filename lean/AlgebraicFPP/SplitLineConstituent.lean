import AlgebraicFPP.SplitAffineAction
import AlgebraicFPP.RegularExchange
import ClassicalFPP.InducingMultiplicityOne
import ClassicalFPP.OrdinaryParameterMultiplicityOne

/-! The selected constituent in normalized inductions with opposite split parameters. -/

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

variable (h : CartanEquivariant P)

/-- At infinitely many parameters on a line through the prescribed
parameter, the module has the same isomorphism class as the twist
of the module with opposite parameter. -/
def HasRegularCartanComparison : Prop :=
  ∃ z : Module.Dual ℂ a, Set.Infinite {t : ℂ |
    Nonempty ((M (ν + t • z)) ≅ twisted h (M (-ν + t • (-z))))}

include K in
/-- If an irreducible subquotient contains a type occurring once in
the inducing restriction, it also occurs on the opposite side at
the prescribed parameter. -/
theorem twisted_subquotient_of_regular_comparison
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ U : q, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (X : Representations.{0} P.pairCoordinates) (hs : X.IsIrreducible)
    (hx : Representations.IsSubquotient X (M ν))
    (δ : CompactType A₀) (ho : δ.Occurs X.coaction)
    (hm : CartanPair.InducingMultiplicityOne L N.parabolicData.compact.coordinate Z δ.action)
    (hline : N.HasRegularCartanComparison Z S ν h) :
    Representations.IsSubquotient X (twisted h (M (-ν))) := by
  let _ := δ.action
  obtain ⟨z, hz⟩ := hline
  have hS := N.split_affine_motion Z K S ν hspan hinter z
  have hT := (N.split_affine_motion Z K S (-ν) hspan hinter (-z)).cartan h
  have hm' (μ : Module.Dual ℂ a) :=
    P.parameter_multiplicity_one L N R.separates hspan hinter _ rfl Z
      (S.character μ) (S.compact_trivial μ) δ.action hm
  refine Representations.IsSubquotient.of_generically_isomorphic
    (U := Fin δ.dim → ℂ) hx hs R.separates R.linearReductivity δ.simple.2 ho
    (hm' ν) ?_ hS hT hz
  unfold twisted
  rw [Representations.inflate_coaction]
  exact hm' (-ν)

end ClassicalFPP.OrdinaryInduction.NormalizedData
