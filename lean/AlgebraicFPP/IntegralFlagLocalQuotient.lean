import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagSelectedImage
import AlgebraicFPP.IntegralFlagLocal

/-! Combining the one-wall restrictions with the on-face image theorem. -/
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


local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → Fin R.blockNumber)
local notation "z₀" => interiorParameter R.exponents (R.movingBlocks I)

include hf in
theorem Grouped.at_local_quotient
    (hs : Refines a R.exponents (R.movingBlocks I))
    (T : Grouped F v k D (ν) (ξ) Q a R.exponents (R.movingBlocks I))
    (E : CompactWeightData P) (U : CompactType A)
    (H : ∃ h : MixedFrame.ZeroCommutant (T.innerModule Z), ∀ t, FixedRoots R.d (z₀) (par t) →
        Nonempty (IntegralComparison.RestrictedPositive ((T.stage Z h).inductionAt t) E
          ((T.stage Z h).stages t) (L.to_opposite (D := D) (Z := Z) hs t)))
    {J₀ : Representations.{0} P.pairCoordinates}
    (q₀ : Quiver.Hom ((M₀) origin a) J₀)
    (hq₀ : Function.Surjective (Representations.linearMap q₀)) (hJ : J₀.IsIrreducible)
    (hl : E.IsLowest J₀.coaction U)
    (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace)
    (hL : L.Local (D := D) (Z := Z) K α ρ)
    (hI : R.Admissible I)
    (h₀ : R.d = 0 → ∀ a b : Grade R.blockNumber, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, F.BlockCone (R := R) η b a) :
    FixedImage (P := P) K α ρ (columnTypes (R := R) K α ρ) U I (fun t ↦ (M₀) t a) :=
  T.at_quotient (Z := Z) (D := D) (I := I) K L hf hs H.choose E U
    (fun t ↦ Classical.choice (H.choose_spec t (fixed_roots hI.block_motion t)))
    q₀ hq₀ hJ hl α ρ (L.ranks_of_local (I := I) (D := D) (Z := Z) K hf α ρ hL hI h₀)

#print axioms Grouped.at_local_quotient
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
