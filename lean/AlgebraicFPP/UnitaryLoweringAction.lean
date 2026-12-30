import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryGenerationByExtremal
import AlgebraicFPP.UnitaryLoweringCounit

/-! Nonvanishing of the lowering determinant on the highest graded coefficient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
variable [FiniteDimensional ℂ g]
open RationalCoinduction
local notation:max "c₀" W:arg => inducingEvaluation (P := Q.ambientPair) (Q := Q.parabolicPair) Q.parabolic W Q.ambientPairPresentation.preservesBracket
local notation:max "Y₀" W:arg => Q.stage.coinduction.obj W

/-- The image of the lowering determinant acts nontrivially on
every coefficient whose evaluation belongs to the prescribed angular
line and is nonzero. -/
theorem lowering_acts (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    {s : ℂ} (hs : s*s = 1) {a : Uₗ}
    (hm : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))))
    (ha : IsDeterminant (Q.loweringEntries k s) a)
    {b : Fin d.length → Bool} (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2)
    (hx : ∀ i, 0 < (d.block k).exponent i)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z) :
    Q.ActsOnAngular b Z (Q.leviToAmbient a) := by
  intro W e he w hw hv h₀
  have hn : e.symm ((c₀ W) w) ≠ 0 :=
    fun h ↦ hw (e.symm.injective (h.trans (map_zero _).symm))
  apply Q.lowering_nonzero k hd hk hs ha ho hx hZ hn hv
  rw [← Q.lowering_counit k hs Z W e he hm w,h₀,map_zero,map_zero]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
