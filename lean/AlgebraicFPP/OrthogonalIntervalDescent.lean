import AlgebraicFPP.OrthogonalTypeDescent
import AlgebraicFPP.OrthogonalComponentCost
import AlgebraicFPP.OrthogonalIntervalSelection
import AlgebraicFPP.OrientedPlaneOrder
import AlgebraicFPP.OrthogonalPlaneFactors

/-! Restriction to the ordinary unitary summand of a positive
interval with its designated lowest compact type. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven SectionThree SectionFour SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
  {A₁ g₁ A₂ g₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [M.Presentation]
  {N : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [N.Presentation]
  {γ₁ : PairConjugation M} {γ₂ : PairConjugation N}
  {Y : Representations.{0} M} {W : Representations.{0} N}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
  (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β)
  (hg : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)

variable {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))]
open CategoryTheory

include hg hα hβ in
theorem interval_ordinary_lowest
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
      γ₁ γ₂ (I.selectedLevi h23).inducing Y W)
    (k₁ : CompactRealization γ₁) (k₂ : CompactRealization γ₂)
    (hc₁ : ∀ x : ℂ ⊗[ℝ] A₁, x*x = x → x = 0 ∨ x = 1)
    (hc₂ : ∀ x : ℂ ⊗[ℝ] A₂, x*x = x → x = 0 ∨ x = 1)
    (i₁ : Function.Injective M.inclusion) (i₂ : Function.Injective N.inclusion)
    (f : g₁ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hL : LiePlaneFactors C L.map.lie (e₀) R.top R.bottom)
    (hf : ∀ H, f (L.map.lie.symm (Q.leviPair.inclusion (C.tangent H))).1 =
      Matrix.diagonal (planeUnitaryDiagonal (e₀) R.top R.bottom H))
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (u : ℝ)
    (hw : d.lowestWeight = R.translatedWeight (e₀) (I.selectedLevi h23).lowestWeight u)
    (hY : Y.IsIrreducible) (hY' : Y.IsHarishChandra)
    {F : UnitarySignatureContext P' p q} (A : UnitaryMatrixCoordinates F)
    (hb : A.HasStandardCompactTypes) (π : PairCover F.conjugation γ₁)
    (hπ : ∀ z, A.lie (π.lie z) = f z) :
    ∃ X' : Representations.{0} P', X'.IsIrreducible ∧ X'.IsHarishChandra ∧
      F.IsLowestOnModule X' d.lowestWeight ∧ ∃ χ : PairCharacter M,
        χ.differential = A.shiftTrace π u ∧ χ.IsUnitary γ₁ ∧ Nonempty (π.shifted χ X' ≅ Y) := by
  let m₀ : Q.l →ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
    f.toLieHom.comp ((LieHom.fst ℂ g₁ g₂).comp L.map.lie.symm.toLieHom)
  have hm := oriented_unitary_plane_order P hθ D Q C hD s hpos R.top R.bottom m₀ hf
  have hR := selected_interval_sites P hθ D Q C hD s I h23 (R := R) U hα hβ hg h₁ h₂ u hw
  have hp := selected_interval_projection P hθ D Q C hD s I h23 U hα hβ
    hR.top hR.bottom h₁ h₂ hg (L.planes C hc₁ hc₂ i₁ i₂ hL)
  rw [U.character_offset] at hp
  let Z := I.selectedLevi h23
  refine L.plane_descent C f hm k₁ k₂ hc₁ hc₂ i₁ i₂ ?_ ?_
    Z.irreducible Z.parameter Z.character Z.lowestType Z.lowestWeight I.weight Z.lowest Z.weight_shift u
    d.lowestWeight hd.2.2.2.2.2.2 hp
    (plane_component_cost_le P hθ D Q C hD s hε hδ hpos I.weight h₁ h₂ hR)
    A hb π hπ hY hY'
  · intro i
    rw [hg]
    exact (U.first hα hβ).grade_one i
  intro j
  rw [hg]
  exact (U.second hα hβ).grade_one j

end ClassicalFPP.SectionSix
