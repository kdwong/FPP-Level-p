import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalImageOnFace
import AlgebraicFPP.IntegralFlagRegular
import AlgebraicFPP.IntegralFlagStage
import AlgebraicFPP.IntegralFlagProduct

/-! Positive induction in stages for a fixed ordering of real blocks. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices

open SectionFour PlaneFlags
open SectionSix.IntegralDatum Langlands.HarishChandra
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    {F : SplitMatrices P R.blockNumber J}
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [ρP : P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]

variable {D : PlaneFlags P M (Fin R.blockNumber → ℂ) R.blockNumber}
    {Z : Representations.{0} M} {k : ℂ}
    (K : ABPTV.CompactRealization A)
    (L : F.BlockIntegrals (R := R) (D.seriesEvaluation Z))
    (hf : FiniteTypeMultiplicities Z.coaction)
    {a : Grade R.blockNumber}
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I
local notation "par" => SignedOrder.line R.exponents (R.movingBlocks I)
local notation "cpt" => K.complexPoints
local notation "M₀" => D.member Z (ν) (ξ)
local notation "V₀" => D.compactPictures Z (ν) (ξ) hf
local notation "W₀" τ:arg => (V₀).coordinates (κ := cpt) (δ := typeAt (cpt) τ)
  (fun b ↦ finite_at_compact_points K _ (D.finite Z (ν) (ξ) hf origin b) τ)
local notation "A₁" => D.onLine Z (ν) (ξ) L.family
local notation "rt" => (L.on_ray (D := D) (Z := Z) I).restrict zero_lt_one
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

abbrev BlockIntegrals.to_opposite (hs : Refines a R.exponents (R.movingBlocks I)) (t : Ray) :=
  (A₁).operator t a (SignedOrder.opposite a) ((rt).forward t _ _ (hs.forward _ t.property _))

def BlockIntegrals.ranks
    (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace) : Prop :=
  ∀ τ, columnTypes (R := R) K α ρ τ →
    WallActions (I := I) α ρ (typeAt (cpt) τ)
      ((W₀ τ).operators (e := par) (A₁) (rt).forward)

theorem Grouped.ordered_image (hI : R.Admissible I)
    (hs : Refines a R.exponents (R.movingBlocks I))
    (T : Grouped F v k D (ν) (ξ) Q a R.exponents (R.movingBlocks I))
    (h : MixedFrame.ZeroCommutant (T.innerModule Z))
    (C₀ : CartanEquivariant P) (E : CompactWeightData P) (U : CompactType A)
    (H : T.OnFace Z K C₀ E R.d h (L.to_opposite (D := D) (Z := Z) hs))
    (hl : E.IsLowest ((M₀) origin a).coaction U)
    (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace)
    (hw : L.ranks (I := I) (D := D) (Z := Z) K hf α ρ) :
    FixedImage (P := P) K α ρ (columnTypes (R := R) K α ρ) U I (fun t ↦ (M₀) t a) :=
  fixed_image (P := P) (S := M₀) (ev := D.eval Z (ν) (ξ))
    K α ρ (columnTypes (R := R) K α ρ) U (V₀) (D.finite Z (ν) (ξ) hf origin)
    (A₁) (rt).forward E a hs (D.determines Z (ν) (ξ) hf a) hl (T.stage Z h)
    (fun Y i q hi hq _ ↦ H.positive hI.block_motion Y i q hi hq)
    (rt).fixed hw

#print axioms Grouped.ordered_image
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
