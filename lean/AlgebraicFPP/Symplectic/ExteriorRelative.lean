import AlgebraicFPP.Symplectic.CoordinateSubpair
import ClassicalFPP.SectionTenFullPair
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.PairHeckeRestriction

/-! Product coordinates for a parabolic subalgebra inside a reductive pair. -/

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

/-- A decomposition of the ambient and parabolic pairs as products.
The second factor belongs in full to the Levi. Only the compact
restriction and the parabolic projection have to commute with the
coordinate maps. -/
structure ExteriorRelative (N : RelativeNormalizedInductionData X L)
    (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)) [Q.ambientPair.Presentation]
    (S : GKCoordinates (ℂ ⊗[ℝ] B) h) [S.Presentation] where
  group : C ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A ⊗[ℝ] B))
  subgroup : D₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] (I ⊗[ℝ] B))
  lie : ((ℂ ⊗[ℝ] g) × h) ≃ₗ⁅ℂ⁆ n
  levi : (Q.l × h) ≃ₗ⁅ℂ⁆ l
  parabolic :
    (LieHom.range (Q.q.incl.prodMap (⊤ : LieSubalgebra ℂ h).incl)) ≃ₗ⁅ℂ⁆ N.parabolic
  full : Identifies (A := C) (B := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    (g := n) (h := (ℂ ⊗[ℝ] g) × h) X
    (productPairCoordinates (A₁ := A) (A₂ := B) P.pairCoordinates S) group lie
  on_levi : Identifies (A := D₀) (B := ℂ ⊗[ℝ] (I ⊗[ℝ] B))
    (g := l) (h := Q.l × h) L
    (productPairCoordinates (A₁ := I) (A₂ := B) Q.leviPair S) subgroup levi
  square : subgroup.toBialgHom.comp N.compact.coordinate =
    (productPairCoordinates_restrictFirst P.pairCoordinates S Q.compactPairRestriction).coordinate.comp
      group.toBialgHom
  parabolic_eq : ∀ x : LieHom.range (Q.q.incl.prodMap (⊤ : LieSubalgebra ℂ h).incl),
    lie x.val = (parabolic x).val
  projection : ∀ (x : Q.q) (y : (⊤ : LieSubalgebra ℂ h)),
    N.projection (parabolic (productParabolicEquiv Q.q (⊤ : LieSubalgebra ℂ h) (x,y))) =
      levi (Q.projection x,y.val)


namespace ExteriorRelative
variable (d : ExteriorRelative N Q S)

theorem ambient : Identifies (B := (J)) (h := (G) × h) N.ambientPair (T) d.subgroup d.lie :=
  d.full.restricted (A' := D₀) (B' := J) (P' := N.ambientPair) (Q' := T)
    N.compact (r) d.subgroup d.square

theorem on_parabolic : Identifies (B := (J)) (h := (pq)) N.parabolicPair (Tp) d.subgroup d.parabolic :=
  d.ambient.subalgebras
    (OverIdentity.of_coaction _ _ N.parabolic.incl N.parabolic_inclusion N.parabolic_adjoint)
    (OverIdentity.parabolic Q.q (p₂)
      (OverIdentity.of_coaction Q.parabolicPair Q.ambientPair Q.q.incl
        Q.parabolic_inclusion Q.parabolic_adjoint)
      (OverIdentity.of_coaction (wholePair S) S (p₂).incl
        (whole_inclusion S) (whole_adjoint S)))
    Subtype.val_injective d.parabolic_eq

theorem parabolic_val (x : Q.q) (y : (⊤ : LieSubalgebra ℂ h)) :
    (d.parabolic ((j) (x,y))).val = d.lie (x.val,y.val) :=
  (d.parabolic_eq _).symm

end ExteriorRelative
end ClassicalFPP.SectionFour
