import AlgebraicFPP.Symplectic.ExteriorRadical
import AlgebraicFPP.Symplectic.ExteriorCoefficient
import AlgebraicFPP.Symplectic.RelativeInflationPoint

/-! The isomorphism of normalized parabolic inducing coefficients. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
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

theorem relative_action (x : Q.q) (y : (⊤ : LieSubalgebra ℂ h)) (v : V.V) :
    (V₁).action ((j) (x,y)) v = (show V.V from (V₀).action (Q.projection x,y.val) v) +
      LinearMap.trace ℂ Q.u (Q.radicalAction x) • v :=
  N.pulled_normalized_action d.on_levi d.on_parabolic hJ V ((j) (x,y))
    (Q.projection x,y.val) _ (d.projection x y) (d.radical_trace x y) v

theorem relative_point (p : (J) →ₐ[ℂ] ℂ) (v : V.V) :
    atPoint p (V₁).coaction v =
      (p.comp (productCoordinateInl I B).toAlgHom) Q.determinantCharacter •
        atPoint p (V₀).coaction v :=
  N.pulled_normalized_point d.on_levi d.on_parabolic hJ V p _ (d.determinant p) v

/-- The very same linear map which identifies the Levi actions identifies
the two normalized parabolic actions. -/
def inflation (f : V.V ≃ₗ[ℂ] (Z.V ⊗[ℂ] Y.V))
    (hf : (V₀).Intertwines (Z₀) f.toLinearMap) : (V₁) ≅ (W₀) := by
  refine Representations.isoOfLinearEquiv f ⟨?_,?_⟩
  · intro a v
    obtain ⟨⟨x,y⟩,rfl⟩ := (j).surjective a
    change f ((V₁).action ((j) (x,y)) v) = (W₀).action ((j) (x,y)) (f v)
    refine (congrArg f (d.relative_action hJ V x y v)).trans
      (Eq.trans ?_ (coefficient_action hJ Z Y x y (f v)).symm)
    rw [map_add,map_smul]
    exact congrArg (fun z : Z.V ⊗[ℂ] Y.V ↦ z +
      LinearMap.trace ℂ Q.u (Q.radicalAction x) • f v) (hf.1 (Q.projection x,y.val) v)
  · symm
    apply colinear_of_algebraicPoints hJ (c := (V₁).coaction) (d := (W₀).coaction) f.toLinearMap
    intro p v
    change f (atPoint p (V₁).coaction v) = atPoint p (W₀).coaction (f v)
    refine (congrArg f (d.relative_point hJ V p v)).trans
      (Eq.trans ?_ (coefficient_point hJ Z Y p (f v)).symm)
    rw [map_smul]
    exact congrArg (fun z : Z.V ⊗[ℂ] Y.V ↦
      (p.comp (productCoordinateInl I B).toAlgHom) Q.determinantCharacter • z)
      (atPoint_natural p (c := (V₀).coaction) (d := (Z₀).coaction) f.toLinearMap hf.2.symm v).symm

end ExteriorRelative
end ClassicalFPP.SectionFour
