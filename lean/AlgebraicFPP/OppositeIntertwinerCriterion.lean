import AlgebraicFPP.HermitianLongIntertwiner
import AlgebraicFPP.OppositeCompactIntegral

/-! The criterion for an operator on a real ordinary induction. -/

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

open ClassicalFPP.SectionSeven

variable (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)
local notation "ι₀" => TensorProduct.mk ℝ ℂ g₀ 1

local notation "Xc" X:max => ABPTV.inCoordinates (P := P.pairCoordinates) R X

include K hr in
/-- A separating pairing and an intertwiner nonzero on the selected
type yield the Hermitian criterion at the given parameter. -/
theorem hermitian_iff_of_evaluation_intertwiner
    (X : HC.{0} R.pair) (hs : Simple X) (ha : (M ν).CompactAdmissible)
    (hx : Representations.IsSubquotient (Xc X) (M ν))
    (δ : CompactType A₀) (ho : δ.Occurs (Xc X).coaction)
    (hm : letI := δ.action; letI := (M ν).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) (M ν).V) = 1)
    (op : (M ν) ⟶ twisted h (M (-ν)))
    (hn : letI := δ.action; letI := (M ν).coaction
      ∃ (a : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) (M ν).V)
        (t : Fin δ.dim → ℂ), Representations.linearMap op (a t) ≠ 0)
    (hpair : N.HasOppositeEvaluationPairing P.preservesBracket Z (κ) (ι₀)
      (S.character (-ν)) (S.character ν)) :
    IsIsomorphicToCartanTwist (P := P) R X ↔ IsHermitian (P := P) R X := by
  have hu := Representations.IsSubquotient.of_intertwiner_nonzero_on_type hx
    ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hs)
    R.linearReductivity δ.action ho hm op hn
  obtain ⟨b,hb,hk,hl⟩ := hpair
  exact hermitian_iff_of_mixed_subquotients X hr h K (M ν) (M (-ν)) hs ha hx hu
    δ ho hm b hb hk hl

end ClassicalFPP.OrdinaryInduction.NormalizedData
