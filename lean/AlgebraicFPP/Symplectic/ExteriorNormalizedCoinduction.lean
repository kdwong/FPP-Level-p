import AlgebraicFPP.Symplectic.ExteriorInflation
import AlgebraicFPP.Symplectic.ExteriorCoinduction
import AlgebraicFPP.Symplectic.CoordinateCoinduction
import ClassicalFPP.NormalizedInductionUnique

/-! Normalized coinduction on a direct factor of a reductive pair. -/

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
theorem normalized_coinduction :
    Nonempty (d.ambient.pull hJ (N.normalizedCoinductionFunctor.obj V) ≅
      productPairTensor Q.ambientPair S hJ (Q.normalizedCoinduced.{0,0,0} Z) Y) := by
  obtain ⟨e⟩ := exteriorCoinduction S Q hJ Z ξ hξ Y
  have ha := d.ambient.pull_coinduced hJ d.on_parabolic
    (inferInstance : L.Presentation).separates N.parabolic.incl (pq).incl
    d.parabolic_eq (RationalCoinduction.isCoinduced.{0,0,0} N.parabolic
      (N.normalizedInflationFunctor.obj V) N.ambient_bracket)
  have hb := RationalCoinduction.isCoinduced.{0,0,0} (P := T) (Q := Tp) (pq) (W₀) (hT)
  obtain ⟨i⟩ := ha.nonempty_iso hb (d.inflation hJ Z Y V f hf)
  exact ⟨i ≪≫ e.symm⟩

end ExteriorRelative
end ClassicalFPP.SectionFour
