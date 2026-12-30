import AlgebraicFPP.CompactAdjoint
import ClassicalFPP.CartanPBWRetraction
import ClassicalFPP.PositiveRootSubalgebraSigns

/-! The compact adjoint exchanges the two nilradicals. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  (P : CartanPair A g)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "σ" => complexificationConjugation g
local notation "adj" => complexEnvelopingAdjoint g
local notation "θ" => complexificationLieEquiv P.theta


namespace CartanPair
variable (C : PositiveCartan (ℂ ⊗[ℝ] g))
  (hC : P.StableCartan C)

include hC in
theorem compactAdjoint_root {α : Dual ℂ C.h} {x : 𝔤} (hx : x ∈ rootSpace C.h (α : C.h → ℂ))
    (hn : x ≠ 0) (hα : 0 < (α (-C.positiveElement)).re) :
    P.compactAdjoint x ∈ rootSpace C.h ((-α : Dual ℂ C.h) : C.h → ℂ) := by
  have hm : (α : C.h → ℂ) ≠ 0 := by
    intro he
    have hz := congrFun he (-C.positiveElement)
    change α _ = 0 at hz
    rw [hz,Complex.zero_re] at hα
    exact lt_irrefl _ hα
  let χ : LieModule.Weight ℂ C.h 𝔤 :=
    ⟨α, fun h ↦ hn (by simpa only [h, LieSubmodule.mem_bot] using hx)⟩
  have hp : χ.IsNonZero := hm
  let β : C.h.root := ⟨χ, by simpa only [LieSubalgebra.root, Finset.mem_filter,
    Finset.mem_univ, true_and] using hp⟩
  apply LieModule.weightSpace_le_genWeightSpace
  apply (LieModule.mem_weightSpace _ _).mpr
  intro T
  have he : α (P.adjointCartan C hC T) = conj (α T) := P.adjointCartan_root C hC β T
  have h := congrArg P.compactAdjoint (IsKilling.lie_eq_smul_of_mem_rootSpace hx
    (P.adjointCartan C hC T))
  change P.compactAdjoint ⁅P.compactAdjoint T.val,x⁆ =
    P.compactAdjoint (α (P.adjointCartan C hC T) • x) at h
  rw [P.compactAdjoint_bracket,P.compactAdjoint_involutive,P.compactAdjoint_smul,
    he,Complex.conj_conj] at h
  change ⁅T.val,P.compactAdjoint x⁆ = (-α) T • P.compactAdjoint x
  rw [LinearMap.neg_apply,neg_smul]
  exact neg_eq_iff_eq_neg.mp h

include hC in
theorem compactAdjoint_negative {x : 𝔤} (hx : x ∈ C.negativeNilradical) :
    P.compactAdjoint x ∈ positiveRootSubalgebra C.h C.positiveElement := by
  let p := positiveRootSubalgebra C.h C.positiveElement
  let S : Submodule ℂ 𝔤 :=
    { carrier := {X | P.compactAdjoint X ∈ p}
      zero_mem' := by simp [compactAdjoint]
      add_mem' := by
        intro X Y hX hY
        have h : P.compactAdjoint (X+Y) = P.compactAdjoint X + P.compactAdjoint Y := by
          simp only [compactAdjoint,map_add,neg_add]
        change P.compactAdjoint (X + Y) ∈ p
        rw [h]
        exact p.add_mem hX hY
      smul_mem' := by
        intro c X hX
        change P.compactAdjoint (c • X) ∈ p
        rw [P.compactAdjoint_smul]
        exact p.smul_mem (conj c) hX }
  have le : C.negativeNilradical.toSubmodule ≤ S := by
    simp only [PositiveCartan.negativeNilradical,positiveRootSubalgebra,
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
    intro y hy
    by_cases hz : y = 0
    · exact hz.symm ▸ S.zero_mem
    have hp : 0 < ((-α) C.positiveElement).re := by
      rw [map_neg] at hα
      exact hα
    have hi : (rootSpace C.h ((-α : Dual ℂ C.h) : C.h → ℂ)).toSubmodule ≤ p.toSubmodule := by
      simp only [p,positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le (-α) (le_iSup_of_le hp le_rfl)
    exact hi (P.compactAdjoint_root C hC hy hz hα)
  exact le hx

end CartanPair
end ClassicalFPP
