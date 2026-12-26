import ClassicalFPP.CompactParabolicInducedCharacter
import ClassicalFPP.CompactParabolicDominance
import ClassicalFPP.ParabolicConjugation

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "A" => Q.q.comap P.k.incl
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The compact Cartan, with its inclusion in the compact Levi. -/
def compactCartanIntoLevi : D.h →ₗ⁅ℂ⁆ L where
  toFun x := ⟨x.val, by
    change ((x : K) : 𝔤) ∈ Q.l
    rw [← C.include_eq]
    exact Q.cartan_le_levi (C.includeCompact x).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

include C in
/-- The positive compact root subalgebra is contained in the compact parabolic. -/
theorem compactPositive_le_parabolic : N₊ ≤ A := by
  intro x hx
  have he : Q.q.toSubmodule = Q.gradingPart {z : ℂ | 0 ≤ z.re} := by
    rw [Q.parabolic_eq_nonnegative_submodule, Q.gradingPart_eq_rootSum]
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq]
  change (x : 𝔤) ∈ Q.q.toSubmodule
  rw [he]
  exact C.compactPositive_le_nonnegativeGrading hx

/-- Levi projection preserves the positive compact root subalgebra. -/
theorem projection_preserves_compactPositive (x : N₊) :
    (Q.compactParabolicProjection (LieSubalgebra.inclusion C.compactPositive_le_parabolic x) : K) ∈ N₊ := by
  let p : A →ₗ⁅ℂ⁆ K := (L).incl.comp Q.compactParabolicProjection
  let j := Q.compactLeviIntoParabolic.comp C.compactCartanIntoLevi
  have hj (t : D.h) : p (j t) = (t : K) :=
    congrArg (fun z : L ↦ (z : K))
      (Q.compactParabolicProjection_compactLevi (C.compactCartanIntoLevi t))
  let E : Submodule ℂ K :=
    ((N₊).toSubmodule.comap p.toLinearMap).map (A).incl.toLinearMap
  have hle : (N₊).toSubmodule ≤ E := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha y hy ↦ ?_
    have hypos : y ∈ N₊ :=
      LieSubmodule.mem_iSup_of_mem a (LieSubmodule.mem_iSup_of_mem ha hy)
    let Y : A := ⟨y, C.compactPositive_le_parabolic hypos⟩
    refine ⟨Y, ?_, rfl⟩
    change p Y ∈ N₊
    apply LieSubmodule.mem_iSup_of_mem a
    apply LieSubmodule.mem_iSup_of_mem ha
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace (M := K) _ _).mpr
    intro t
    have ht : ⁅j t, Y⁆ = a t • Y := by
      apply Subtype.ext
      exact C.compactRootSpace_lie_eq_smul a hy t
    change ⁅(t : K), p Y⁆ = a t • p Y
    rw [← hj, ← p.map_lie, ht, map_smul]
  obtain ⟨y, hy, he⟩ := hle x.property
  have hn : y = LieSubalgebra.inclusion C.compactPositive_le_parabolic x := Subtype.ext he
  exact hn ▸ hy

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The canonical image of a compact Levi highest vector has the same
weight and is highest for the full compact algebra. -/
theorem compactParabolicInducedGenerator_highest
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (ν : C.Weight) {v : V} (hv : v ≠ 0)
    (ht : ∀ H : D.h, d (C.compactCartanIntoLevi H) v = ν H • v)
    (hp : ∀ X : L, (X : K) ∈ N₊ → d X v = 0) :
    let jV := compactLieInducedGenerator (A) (d.comp Q.compactParabolicProjection)
    jV v ≠ 0 ∧ (∀ H : D.h, ι (H : K) • jV v = ν H • jV v) ∧
      ∀ X : N₊, ι (X : K) • jV v = 0 := by
  let dA := d.comp Q.compactParabolicProjection
  let jV := compactLieInducedGenerator (A) dA
  refine ⟨fun h ↦ hv ((compactLieInducedGenerator_injective (A) dA) (h.trans jV.map_zero.symm)),
    ?_, ?_⟩
  · intro H
    let T := Q.compactLeviIntoParabolic (C.compactCartanIntoLevi H)
    change ι (T : K) • jV v = ν H • jV v
    rw [compactLieInducedGenerator_intertwines]
    change jV (d (Q.compactParabolicProjection T) v) = _
    rw [Q.compactParabolicProjection_compactLevi, ht, jV.map_smul]
  · intro X
    let T := LieSubalgebra.inclusion C.compactPositive_le_parabolic X
    change ι (T : K) • jV v = 0
    rw [compactLieInducedGenerator_intertwines]
    change jV (d (Q.compactParabolicProjection T) v) = 0
    rw [hp _ (C.projection_preserves_compactPositive X), jV.map_zero]

end ClassicalFPP.BottomLayerCartan

