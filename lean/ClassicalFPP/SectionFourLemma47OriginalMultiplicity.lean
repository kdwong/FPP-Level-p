import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.Lemma47CoefficientMultiplicity
import ClassicalFPP.RationalComoduleHomSpace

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action
local notation "χ" => (lemma47LowestCompactCharacter (m := m) (j := j) (b := b))
local notation "φ" => lemma47CompactReflectionAction R j b m
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (l : ℕ) : FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin l) ℝ).incl.toLinearMap Subtype.val_injective
private local instance (δ : CompactType A₀) : LieRingModule (Matrix I I ℂ) (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ (Matrix I I ℂ) (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ)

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
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor

set_option maxHeartbeats 65000 in
include e d hd he in
/-- The enlarged lowest type has multiplicity one in the normalized
ordinary standard module with the prescribed inducing coefficient. -/
theorem lemma47_original_multiplicity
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
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (t : Lemma47SplitBlock R j b → ℂ) :
    let S := std A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y) t
    Module.finrank ℂ (homSpace δ.action S.coaction) = 1 := by
  let X := ABPTV.inCoordinates (splitSymplecticPresentation m) Y
  let S := std A k hk X t
  let Z := indcoef A k hk X
  let c : TauCeti.Comodule ℂ B (V δ) := corestrictRationalComodule (r).toCoalgHom δ.action
  have hstd : Module.finrank ℂ (homSpace δ.action S.coaction) =
      Module.finrank ℂ (homSpace c Z.coaction) :=
    lemma47SplitStandardModule_finrank e d hd he A k hk X t δ.action
  have hcoef : Module.finrank ℂ (homSpace c Z.coaction) = 1 :=
    lemma47_original_coefficient_multiplicity (n := n) (m := m) (R := R) (j := j) (b := b)
      e d hd he A hA k hk Y hY u hu hscalar hlower δ μ e₀ hμ hδ
  exact hstd.trans hcoef

end ClassicalFPP.SectionFour
