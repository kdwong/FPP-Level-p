import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.OriginalCompactMultiplicity

/-! Multiplicity one in the original normalized standard module. -/

noncomputable section
open Langlands.HarishChandra

open Matrix WithConv LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option diagnostics true
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Rot" => Lemma47CompactRotationProduct R j b m
local notation "F" => Lemma47CompactReflectionProduct R
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "C" => ℂ ⊗[ℝ] A₀
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action
local notation "χ" => (lemma47LowestCompactCharacter (m := m) (j := j) (b := b))
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (l : ℕ) : FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin l) ℝ).incl.toLinearMap Subtype.val_injective
private local instance (δ : CompactType A₀) : LieRingModule (Matrix I I ℂ) (Fin δ.dim → ℂ) :=
  LieRingModule.compLieHom (Fin δ.dim → ℂ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ (Matrix I I ℂ) (Fin δ.dim → ℂ) :=
  LieModule.compLieHom (Fin δ.dim → ℂ) (ρ δ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "g" => (lemma47CompactIsotropicFrame (n := n + 1) (m := m) (R := R) (j := j) (b := b) e)
local notation "a" => lemma47NativePointOfMatrix (n + 1) (g)
local notation "eRow" => ((lemma47ProductAxes (R := R) (j := j) (b := b) (m := m)).trans e)
local notation "p" => (lemma47SplitRotationPoint (n := n + 1) (m := m) (R := R) (j := j) (b := b) e d hd he)
local notation "eC" => (lemma47SplitCompactReflectionEquiv (n := n + 1) (m := m) (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "std" => (lemma47SplitStandardModule (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

attribute [local irreducible] lemma47SplitInducingCoefficient

private def coefficientHomRank {B₁ B₂ U V : Type}
    [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (φ : B₁ →ₐc[ℂ] B₂) (cU : TauCeti.Comodule ℂ B₁ U) (cV : TauCeti.Comodule ℂ B₂ V) : ℕ :=
  letI : TauCeti.Comodule ℂ B₂ U := corestrictRationalComodule φ.toCoalgHom cU
  letI := cV
  Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B₂ U V)

set_option maxHeartbeats 170000 in
include e d hd he in
theorem lemma47_original_coefficient_multiplicity
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (u : Y.obj.V) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ, originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u =
      ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0)
    (δ : CompactType A₀) (μ : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))) :
    let Z := indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
    coefficientHomRank (r) δ.action Z.coaction = 1 := by
  intro Z
  unfold coefficientHomRank
  have hfinite : Module.finrank ℂ (lemma47InducingCharacterSubspace e d hd he Z.coaction A k) = 1 := lemma47InducingCharacterSpace (n := n + 1) (m := m)
    (R := R) (j := j) (b := b) e d hd he A k hk Y hY u hu hscalar hlower
  have hcompat := lemma47_detected_weight_compatible (n := n + 1) (m := m)
    (R := R) (j := j) (b := b) e d hd he A hA k hk Y hY u hu hscalar hlower
    (V := Fin δ.dim → ℂ) δ.action
  exact original_multiplicity_corestriction (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he A hA k hk (U := Z.V) Z.coaction δ μ e₀ hμ hδ hfinite
    (fun f hf β x hx hv horder ↦ hcompat β x hx f hf hv horder)

end ClassicalFPP.SectionFour
