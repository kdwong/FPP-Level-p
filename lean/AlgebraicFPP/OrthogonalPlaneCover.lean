import AlgebraicFPP.DefiniteBlockCover
import AlgebraicFPP.MatrixCoverByBlocks
import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalPlaneActions

/-! The inclusion of a positive orthogonal summand defines a real
covering of the corresponding unitary group. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option Elab.async false
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem compact_image {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
    (t : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) : P.inclusion t ∈ P.k :=
  (show P.inclusion.range = P.k from P.range_eq_fixed) ▸
    (show P.inclusion t ∈ P.inclusion.range from P.inclusion.mem_range_self t)

open SectionSeven
section
open SectionFour Matrix TauCeti.Comodule TauCeti.GeneralLinear Langlands.LinearAlgebraicGroups
variable {p q : ℕ}
local notation "y₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "y₂" => (fun i : Fin q ↦ finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q))

/-- Restricting the indicated matrix action to either definite block
gives a rational differential on the generated compact group. -/
private abbrev DefiniteRestriction {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
    (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
    {L : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {m : ℕ} (Y : L → Matrix (Fin m) (Fin m) ℂ)
    (c : Fin m → Bool) : Prop :=
  ∀ (M : GKCoordinates (ℂ ⊗[ℝ] CompactFactor.coordinate U) L) [M.Presentation],
      (∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (CompactFactor.restrict U) t)) →
      ∀ {n : ℕ} (u : Fin n → Fin m), Function.Injective u → ∀ b : Bool,
        (∀ i, i ∈ Set.range u ↔ c i = b) →
        RationalMatrixDifferential (B := ℂ ⊗[ℝ] CompactFactor.coordinate U) (fun t ↦ (Y (M.inclusion t)).submatrix u u)

/-- For every presentation of the restricted compact action and every compatible
real structure, the given isomorphism of Lie algebras is induced by a real covering
of the corresponding unitary pair. -/
abbrev HasUnitaryBlockCover {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
    (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
    {L : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} (f : L ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
    (P' : GKCoordinates (ℂ ⊗[ℝ] A') g') [P'.Presentation] : Prop :=
  ∀ (M : GKCoordinates (ℂ ⊗[ℝ] CompactFactor.coordinate U) L) [M.Presentation]
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (CompactFactor.restrict U) t))
    (γ : PairConjugation M) (hγ : ∀ x, (γ.lie x).val = complexificationConjugation g x.val)
    {F : UnitarySignatureContext P' p q} (N : UnitaryMatrixCoordinates F),
    ∃ T : PairCover F.conjugation γ, ∀ x, N.lie (T.lie x) = f x

/-- On restricting a compact action the block range and the rationality
of the two definite actions suffice, uniformly in the presentation. -/
private theorem cover_of_restriction {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
    (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
    {L : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} (f : L ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hc : ∀ x y : L, y.val = complexificationConjugation g x.val →
      f y = -(unitarySignatureMatrix p q * (f x).conjTranspose * unitarySignatureMatrix p q))
    (hs : ∀ (M : GKCoordinates (ℂ ⊗[ℝ] CompactFactor.coordinate U) L),
      (∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (CompactFactor.restrict U) t)) →
      ∀ (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ),
        ∃ t, f (M.inclusion t) = unitaryBlockDiagonal X Y)
    (he : ∀ x : L, x.val ∈ P.k → f x = unitaryBlockDiagonal
      (fun i k ↦ f x ((y₁) i) ((y₁) k)) (fun i k ↦ f x ((y₂) i) ((y₂) k)))
    (c : Fin (p+q) → Bool)
    (hx : ∀ i, i ∈ Set.range (y₁) ↔ c i = true)
    (hy : ∀ i, i ∈ Set.range (y₂) ↔ c i = false)
    (ha : DefiniteRestriction P U (L := L) (m := p+q) (fun t ↦ f t) c)
    {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
    (P' : GKCoordinates (ℂ ⊗[ℝ] A') g') [P'.Presentation] :
    HasUnitaryBlockCover P U f P' := by
  intro M _ hi γ hγ F N
  exact cover_of_definite_blocks (P := P') (Q := M) (F := F) (V := ℂ ⊗[ℝ] g) N (generated_connected U) γ f
    (fun x ↦ x.val) (fun t ↦ P.inclusion (coordinateTangentMap (CompactFactor.restrict U) t)) (fun x ↦ x ∈ P.k)
    (fun t ↦ compact_image P (coordinateTangentMap (CompactFactor.restrict U) t)) hi (complexificationConjugation g) hγ
    hc (hs M hi) he c hx hy (fun {n} u hu b h ↦ ha M hi (n := n) u hu b h)
end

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
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)

local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "S₁" => intervalSupport (d₀)
local notation "L₁" => block (φ) (S₁) (X₀)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
local notation "F₁" => PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R)

open IsotropicRescaling

open SectionFour Matrix
local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E
local notation "U₁" => CompactFactor.summandTangents Q (φ) (S₁)
open ABPTV RationalComodule

section
local notation "I₀" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "w₀" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
include hθ in
/-- Rationality of a definite block for the compact group generated
by the prescribed tangent vectors. -/
private theorem plane_action_of_restriction (hp : HasSignatureAction P)
    (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)))
    {m : ℕ} {S : Set (I₀)} {d : (I₀) → ℂ} {j : Fin m → (I₀)}
    (E : PairedLevel (opp) S d (1 : ℂ) j) (L : LieSubalgebra ℂ (𝔤))
    (hc : ∀ t : L, ⁅((φ) t.val).val, diagonal d⁆ = 0)
    (Y : L → Matrix (Fin m) (Fin m) ℂ)
    (hy : ∀ (t : L) i k, Y t i k = rescale (w₀) ((φ) t.val).val (j i) (j k)) :
    DefiniteRestriction P U (L := L) (m := m) Y ((c₀) ∘ j) := by
  intro M _ hi n u hu v hv
  exact definite_block_action (B := ℂ ⊗[ℝ] CompactFactor.coordinate U) P hθ hp
    (generated_connected U) (CompactFactor.restrict U) E L hc Y hy M hi u hu v hv

end

variable {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]

/-- The normalized factor on the chosen planes is induced by a real
covering for every realization of their compact action. -/
theorem normalizedPlaneFactor_cover (E : F₁) (K : CompactRealization A₀)
    (hp : HasSignatureAction P) :
    HasUnitaryBlockCover (p := p) (q := q) P (U₁) (L := L₁) (f₁ E) P' :=
  cover_of_restriction (p := p) (q := q) P (U₁) (L := L₁) (f₁ E)
    (normalizedPlaneFactor_real P hθ D Q C hD s (R := R) E)
    (normalizedPlaneFactor_all_blocks P hθ D Q C hD s (R := R) E K)
    (normalizedPlaneFactor_blocks P hθ D Q C hD s (R := R) E)
    (orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b) ∘ s.unitaryAxis R)
    (s.unitaryAxis_top_range R) (s.unitaryAxis_bottom_range R)
    (plane_action_of_restriction P hθ hp (U₁) (m := p+q) (d := d₀) (S := S₁)
      (j := s.unitaryAxis R) E (L₁)
      (PairedLevel.commute (φ) (X₀) (signature_paired_grading P hθ D Q C hD))
      (fun x ↦ (f₁ E) x) (normalizedPlaneFactor_entry P hθ D Q C hD s (R := R) E)) P'

end ClassicalFPP.SectionSix
