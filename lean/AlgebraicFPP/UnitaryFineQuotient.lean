import AlgebraicFPP.UnitaryCoverKernel
import AlgebraicFPP.ExteriorAlgebraicCover
import AlgebraicFPP.Symplectic.NestedBlockCoordinates

/-! The quotient condition in the Lie algebra of the fine Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D E h : Type}
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℂ D]
  [CommRing E] [HopfAlgebra ℝ E] [LieRing h] [LieAlgebra ℂ h]
  (Q : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D)
  (S : GKCoordinates (ℂ ⊗[ℝ] E) h) [W : S.Presentation]

local notation "J" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
variable {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [M.Presentation]
  (hc : ∀ z : ℂ ⊗[ℝ] (B ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)
  (hk : ∀ z : ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)

local notation "K₁" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)
variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P₀ B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P₀ B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {γ : PairConjugation M} (π : SectionSeven.PairCover F.conjugation γ)
  (b₀ : AlgebraicCover (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) Q₂.leviPair (productPairCoordinates M S))

local notation "c₀" => π.algebraic.exterior S hk
variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] E)))
  (χ : PairCharacter (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) (productPairCoordinates M S))
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S) (U : Representations.{0} Q₁.leviPair)

/-- An equivariant quotient from the indicated ordinary series on
the first summand, tensored with a module on the remaining summands.
The equation is written in the Lie algebra of the original group. -/
def FineQuotient : Prop :=
  ∃ f : Z.V ⊗[ℂ] Y.V →ₗ[ℂ] U.V, Function.Surjective f ∧
    ∀ (x : Q.levi) (y : h) (w : Q₁.l),
      w.val = (b₀.lie (π.lie.symm x.val,y)).val → ∀ v,
      f ((productPairTensor Q.leviPair S hJ Z Y).action (x,y) v) =
        U.action w (f v) + χ.differential (π.lie.symm x.val,y) • f v

variable {D₀ : Type} [CommRing D₀] [HopfAlgebra ℂ D₀]
  {L : InductionStage (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) (productPairCoordinates M S) D₀}
  (b : StageCover N.relative.stage L) (c : StageCover (Q.stage.exterior S hc) L)

theorem radical_match (hb : b.F = b₀) (he : c.F = (c₀))
    (hr : ∀ z : l × h, (b₀.lie z).val ∈ Q₁.u ↔ π.lie z.1 ∈ Q.radical ∧ z.2 = 0) :
    Q.RadicalMatch S hc b c := by
  intro x y
  rw [hb,he,N.relative_radical_iff,AlgebraicCover.exterior_symm,hr]
  change π.lie (π.lie.symm x.val) ∈ Q.radical ∧ y.val = 0 ↔ _
  rw [π.lie.apply_symm_apply]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩

theorem fine_maps_onto
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)))]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ D₀)]
    (hb : b.F = b₀) (he : c.F = (c₀))
    (hl : ∀ z : l × h, (b₀.lie z).val ∈ Q₁.l ↔ π.lie z.1 ∈ Q.levi)
    (hr : Q.RadicalMatch S hc b c) (hU : Q.FineQuotient S π b₀ hJ χ Z Y U) :
    Q.MapsOnto S hc b c hJ χ Z Y hr U := by
  obtain ⟨f,hf,ha⟩ := hU
  refine ⟨f,hf,?_⟩
  intro x y v
  let r := Q.relativeProduct S hc b c hr
  let z := r.parabolic (LieSubalgebra.inclusion Q.levi_le x,y)
  have hz : z.val = b₀.lie (π.lie.symm x.val,y.val) := by
    have e := Q.included_parabolic S hc b c (LieSubalgebra.inclusion Q.levi_le x) y
    rw [hb,he,AlgebraicCover.exterior_symm] at e
    exact e
  have hw : z.val.val ∈ Q₁.l := by
    rw [hz,hl]
    change π.lie (π.lie.symm x.val) ∈ Q.levi
    rw [π.lie.apply_symm_apply]
    exact x.property
  let w : Q₁.l := ⟨z.val.val,hw⟩
  have hj : r.levi x y = w := by
    have h : z = N.relativeLeviInParabolic w := Subtype.ext (Subtype.ext rfl)
    exact (congrArg N.relative.projection h).trans
      ((N.projection_eq (N.relativeLeviInParabolic w)).trans (Q₁.projection_levis w))
  change _ = U.action (r.levi x y) (f v) + χ.differential (c.F.lie.symm (x.val,y.val)) • f v
  rw [hj,he,AlgebraicCover.exterior_symm]
  exact ha x y.val w (congrArg Subtype.val hz) v

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
