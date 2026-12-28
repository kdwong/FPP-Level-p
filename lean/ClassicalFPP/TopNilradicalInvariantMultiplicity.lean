import ClassicalFPP.TopNilradicalClassInvariantAction
import ClassicalFPP.NilradicalTopMultiplicityEdge

noncomputable section

set_option quotPrecheck false

open TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open ClassicalFPP.Representations Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} {T : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  [AddCommGroup T] [Module ℂ T] [TauCeti.Comodule ℂ B T]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "R" => Q.noncompactRadicalDegree
local notation "n" => 0 + R
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "d" => Q.nilradicalMultiplicityDifferential hB X (U := T)
local notation "F" => Q.nilradicalMultiplicityFiltration hB X (U := T)
local notation "cl" => Q.nilradicalMultiplicityCycleClass hB X (U := T)

/-- The multiplicity cocycles in the highest transverse filtration term. -/
abbrev topNilradicalMultiplicityCycles :=
  F n R ⊓ LinearMap.ker (d n)

local notation "W" => Q.topNilradicalMultiplicityCycles hB X (T := T)

variable (a : fixedEnvelopingSubalgebra P.adjoint P.preservesBracket)
local notation "p" => Q.nilradicalInvariantValueEnd hB X a
local notation "op" => Q.nilradicalCochainValueEnd hB X p n

/-- The ambient invariant action preserves the actual top-transverse
multiplicity cocycles. -/
def topNilradicalMultiplicityInvariantEnd : Module.End ℂ W := by
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Q.compactLeviTangent_finiteDimensional
  let _ := ((J).term n).coaction
  let _ := ((J).term (n + 1)).coaction
  exact
    { toFun := fun z ↦ ⟨(op).comp z.val,
        ⟨fun t ↦ Q.nilradicalCochainValueEnd_filtration hB X p (z.property.1 t),
          Hom.ext fun t ↦ Q.nilradicalCochainValueEnd_topCycle hB X p
            (Q.nilradicalInvariantValueEnd_commutes hB X a) (z.val t) (z.property.1 t)
            (DFunLike.congr_fun z.property.2 t)⟩⟩
      map_add' := fun z w ↦ Subtype.ext (Hom.comp_add op z.val w.val)
      map_smul' := fun v z ↦ Subtype.ext (Hom.comp_smul v op z.val) }

@[simp]
theorem topNilradicalMultiplicityInvariantEnd_apply (z : W) (t : T) :
    (Q.topNilradicalMultiplicityInvariantEnd hB X a z).val t = op (z.val t) := rfl

/-- The map from top-transverse cocycles to actual Levi cohomology
intertwines the ambient invariant action with the relative projection. -/
theorem topNilradicalMultiplicityInvariantEnd_class
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (z : W) (t : T) :
    (cl n ⟨(Q.topNilradicalMultiplicityInvariantEnd hB X a z).val,
        (Q.topNilradicalMultiplicityInvariantEnd hB X a z).property.2⟩) t =
      UniversalEnvelopingAlgebra.lift ℂ ((J).cohomology n).action
        (Q.cohomologicalFixedEnvelopingProjection hA hB hc a).val (cl n ⟨z.val, z.property.2⟩ t) := by
  let w : ((J).cycles n).asGK.V :=
    ⟨z.val t, DFunLike.congr_fun z.property.2 t⟩
  exact Q.nilradicalInvariantValueEnd_top_class hB X hA hc a w (z.property.1 t)

end ClassicalFPP.ProperThetaStableParabolic
