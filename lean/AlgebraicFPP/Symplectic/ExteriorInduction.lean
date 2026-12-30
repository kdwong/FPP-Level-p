import AlgebraicFPP.Symplectic.ExteriorNormalizedCoinduction
import AlgebraicFPP.Symplectic.ExteriorZuckerman
import AlgebraicFPP.Symplectic.ExteriorDegree
import ClassicalFPP.SectionTenZuckermanTransport

/-! Normalized right cohomological induction on a single factor. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open SectionTen
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I g h C D₀ n l : Type}
  [CommRing C] [HopfAlgebra ℂ C] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing n] [LieAlgebra ℂ n] [LieRing l] [LieAlgebra ℂ l]
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℂ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] 
  {X : GKCoordinates C n} [X.Presentation] {L : GKCoordinates D₀ l} [L.Presentation]
  {N : RelativeNormalizedInductionData X L}
  {S : GKCoordinates (ℂ ⊗[ℝ] B) h} [D : S.Presentation]
  {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S
local notation "T" => productPairCoordinates Q.ambientPair S
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S Q.compactPairRestriction
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S)
local notation "Tl" => productPairCoordinates Q.leviPair S
local notation "j" => productParabolicEquiv Q.q (p₂)

namespace ExteriorRelative
variable (d : ExteriorRelative N Q S)
variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S)

local notation "Z₀" => productPairTensor Q.leviPair S hJ Z Y
local notation "Z₁" => productPairTensor Q.parabolicPair (wholePair S) hJ
  (Q.normalizedParabolic Z) (wholeModule S Y)
local notation "W₀" => productParabolicCoefficient Q.q (p₂) Q.parabolicPair
  (wholePair S) hJ (Q.normalizedParabolic Z) (wholeModule S Y)
variable (V : Representations.{0} L)
local notation "V₀" => d.on_levi.pull hJ V
local notation "V₁" => d.on_parabolic.pull hJ (N.normalizedInflationFunctor.obj V)
local notation "V₂" => Representations.inflate N.projection N.projection_inclusion
  N.projection_adjoint V
variable (f : V.V ≃ₗ[ℂ] (Z.V ⊗[ℂ] Y.V))
  (hf : (d.on_levi.pull hJ V).Intertwines (productPairTensor Q.leviPair S hJ Z Y)
    f.toLinearMap)
  (ξ : Module.Dual ℂ Q.C.h) (hξ : Q.HasLeviInfinitesimalCharacter Z ξ)

local notation "hT" => (inferInstance : (T).Presentation).preservesBracket
local notation "hR" => (inferInstance : (R).Presentation).preservesBracket

include hf hξ in
/-- Relative induction of an exterior product is the exterior product
of the induction on the first factor and the unchanged second module.
This statement holds in every degree. -/
theorem induction_iso (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hX : EnvelopingCoaction.PreservesBracket X.adjoint)
    (hY : HasFiniteMultiplicities Y.coaction) (m : ℕ) :
    Nonempty (d.full.pull hK ((N.rightInductionFunctor hX m).obj V) ≅
      productPairTensor P.pairCoordinates S hK (Q.rightCohomologicalInduction m Z) Y) := by
  obtain ⟨u⟩ := d.normalized_coinduction hJ Z Y V f hf ξ hξ
  let e := d.full.derived (B := K) (B' := J) (Q := R) (Q' := T) hK N.compact (r) d.subgroup d.square d.ambient hJ
    hX N.ambient_bracket (hR) (hT) m (N.normalizedCoinductionFunctor.obj V)
  let z := zuckermanDerived (hR) (hT) (r).coordinate.toCoalgHom.toLinearMap m
  let a := exteriorZuckerman S Q.compactPairRestriction hK hJ Y hY
    (Q.normalizedCoinduced.{0,0,0} Z) m
  exact ⟨e ≪≫ z.mapIso u ≪≫ a.symm⟩

include hf hξ in
theorem middle_induction_iso (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hX : EnvelopingCoaction.PreservesBracket X.adjoint)
    (hY : HasFiniteMultiplicities Y.coaction) :
    Nonempty (d.full.pull hK ((N.rightInductionFunctor hX N.degree).obj V) ≅
      productPairTensor P.pairCoordinates S hK (Q.rightCohomologicalInduction Q.degree Z) Y) := by
  rw [d.degree]
  exact d.induction_iso hJ Z Y V f hf ξ hξ hK hX hY Q.degree

end ExteriorRelative
end ClassicalFPP.SectionFour
