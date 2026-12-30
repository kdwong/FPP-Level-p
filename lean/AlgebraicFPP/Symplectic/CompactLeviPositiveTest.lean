import AlgebraicFPP.Symplectic.LeviPositiveTest
import ClassicalFPP.CompactLeviLieCartan

/-! Testing highest vectors of the compact Levi. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.l.comap P.k.incl
local notation "L₀" => AlgebraicGroupLieAlgebra ℂ B

variable [IsKilling ℂ P.k] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A vector of a compact Levi type is annihilated by the positive radical
if each positive root vector annihilates it. The defining element may be
replaced by any element of the same open chamber. -/
theorem positive_test (H : D.h)
    (hH : positiveRootSubalgebra D.h H = positiveRootSubalgebra D.h D.positiveElement)
    (f : L₀ →ₗ[ℂ] V)
    (test : ∀ (Y : L₀) (χ : Module.Dual ℂ D.h),
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
      0 < (χ H).re → (∀ T, ⁅C.tangent T,Y⁆ = χ T • Y) → f Y = 0) :
    ∀ Y, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl → f Y = 0 := by
  let i : L₀ →ₗ⁅ℂ⁆ P.k := (L).incl.comp C.compactLeviLieEquiv.toLieHom
  have hi : Function.Injective i := fun _ _ he ↦
    C.compactLeviLieEquiv.injective (Subtype.ext he)
  have hj (T : D.h) : i (C.tangent T) = T.val :=
    congrArg Subtype.val (C.compactLeviLieEquiv_tangent T)
  have hm (Y : L₀) : i Y ∈ positiveRootSubalgebra D.h H ↔
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl := by
    rw [hH]
    constructor
    · exact fun hY ↦ ⟨i Y, hY, C.compactLeviLieEquiv_ambient Y⟩
    · rintro ⟨Z,hZ,h⟩
      have e : Z = i Y := Subtype.ext (h.trans (C.compactLeviLieEquiv_ambient Y).symm)
      exact e ▸ hZ
  intro Y hY
  exact vanishes_on_positive_of_root_vectors D.h H i hi C.tangent hj f
    (fun X χ hX ↦ test X χ ((hm X).mp hX)) Y ((hm Y).mpr hY)

end ClassicalFPP.BottomLayerCartan
