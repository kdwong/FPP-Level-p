import AlgebraicFPP.SplitOrdinaryPairing
import AlgebraicFPP.OppositeCompactIntegral

/-! A mixed evaluation form suffices on the two opposite inductions. -/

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
local notation "κ" => K.complexPoints
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  (S : SplitData N a) (ν : Module.Dual ℂ a)

local notation "M" μ:max => (I (S.character μ))

open ClassicalFPP.SectionSeven CompactMultiplicity

variable (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)
local notation "ι₀" => TensorProduct.mk ℝ ℂ g₀ 1

local notation "Xc" X:max => ABPTV.inCoordinates (P := P.pairCoordinates) R X

include K hr in
/-- The comparison on a line and a separating mixed form suffice. An
auxiliary positive form on the whole compact picture is unnecessary. -/
theorem compactRealFormPairing_of_opposite_evaluation
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ U : q, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (X : HC.{0} R.pair) (hs : Simple X) (hZ : Z.CompactAdmissible)
    (hx : Representations.IsSubquotient (Xc X) (M ν))
    (δ : CompactType A₀) (ho : δ.Occurs (Xc X).coaction)
    (hm : CartanPair.InducingMultiplicityOne L N.parabolicData.compact.coordinate Z δ.action)
    (hpair : N.HasOppositeEvaluationPairing P.preservesBracket Z (κ) (ι₀)
      (S.character (-ν)) (S.character ν))
    (hline : N.HasRegularCartanComparison Z S ν h) :
    HasCompactRealFormPairing (P := P) X := by
  have hp : (q).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan
  have hi := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hu := N.twisted_subquotient_of_regular_comparison Z K S ν h
    hspan hinter (Xc X) hi hx δ ho hm hline
  have hm' := P.parameter_multiplicity_one L N R.separates hspan hinter _ rfl Z
    (S.character ν) (S.compact_trivial ν) δ.action hm
  have ha := N.compactAdmissible_induction P.preservesBracket (S.character ν)
    (S.compact_trivial ν) Z hZ hp
  obtain ⟨b,hb,hk,hl⟩ := hpair
  exact compactRealFormPairing_of_mixed_subquotients X hr h K (M ν) (M (-ν))
    hs ha hx hu δ ho hm' b hb hk hl

end ClassicalFPP.OrdinaryInduction.NormalizedData
