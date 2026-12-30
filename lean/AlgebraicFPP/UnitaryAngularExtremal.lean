import AlgebraicFPP.UnitarySingleScalar
import AlgebraicFPP.UnitaryTwoRowTensor
import AlgebraicFPP.UnitaryTwoRowLie

/-! Recognition of an extremal vector under a scalar shift of the adjoint action. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation "B₀" => ℂ ⊗[ℝ] A
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)

abbrev topBracket (p q : ℕ) :=
  (LieAlgebra.ad ℂ (UnitaryMatrixLie p q)).comp (leftBlock p q)

abbrev bottomBracket (p q : ℕ) :=
  (LieAlgebra.ad ℂ (UnitaryMatrixLie p q)).comp (rightBlock p q)

theorem brackets_commute (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix (Fin q) (Fin q) ℂ) :
    Commute (topBracket p q U) (bottomBracket p q V) := by
  have h := (LieAlgebra.ad ℂ (M)).map_lie (leftBlock p q U) (rightBlock p q V)
  rw [blocks_commute,map_zero] at h
  have he : ⁅topBracket p q U,bottomBracket p q V⁆ = 0 := h.symm
  rw [Ring.lie_def,sub_eq_zero] at he
  exact he

/-- A linear map from the adjoint representation with its compact
action shifted by the angular character. -/
def AngularMap (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q)
    (f : (M) →ₗ[ℂ] (F.representation d).V) : Prop :=
  ∀ T : K, ∀ Y, (F.representation d).action (P.inclusion T) (f Y) =
    d.angularTrace 0 (C.compactMatrixMap T) • f Y + f ⁅C.compactMatrixMap T,Y⁆

theorem AngularMap.extremal (hc : C.HasStandardCompactTypes)
    (hd : d.IsValid) (h : d.length = 1) (hp : 0 < p) (hq : 0 < q)
    {ν : UnitaryWeight p q} (hν : ν.IsDominantIntegral)
    {f : (M) →ₗ[ℂ] (F.representation d).V} (hf : AngularMap C d f)
    {w : M} (hw : RowExtremal (topBracket p q) d.lowestWeight.top ν.top w)
    (hw' : RowExtremal (bottomBracket p q) d.lowestWeight.bottom ν.bottom w) :
    f w ∈ F.weightSpace d ν hν := by
  let hμ := hd.2.2.2.2.2.2
  let τ := F.compactType d.lowestWeight hμ
  let δ := F.compactType ν hν
  obtain ⟨_,y,l,b,_,hb,_,he⟩ := compact_two_row_tensor C.compact hp hq hμ hν
    (hc.1 _ hμ) (hc.1 _ hν) (topBracket p q) (bottomBracket p q)
    brackets_commute hw hw'
  let φ : (Vᶜ δ) →ₗ[ℂ] (F.representation d).V :=
    f.comp ((HighestGrade.contract l).comp b)
  have hφ (T : K) (u : Vᶜ δ) :
      φ (typeLie δ T u) = (F.representation d).action (P.inclusion T) (φ u) := by
    have hs : topBracket p q (topVelocity C.compact T) +
        bottomBracket p q (bottomVelocity C.compact T) =
          LieAlgebra.ad ℂ (M) (C.compactMatrixMap T) := by
      unfold topBracket bottomBracket
      rw [LieHom.comp_apply,LieHom.comp_apply,← map_add,blocks_add]
      exact congrArg (LieAlgebra.ad ℂ (M)) (C.inclusion T).symm
    have ht (v : Vᶜ τ) :
        typeLie τ T v = d.angularTrace 0 (C.compactMatrixMap T) • v :=
      single_scalar_type hc hd h T v
    simp only [φ,LinearMap.comp_apply]
    rw [he,hs,contract_of_scalar ht,map_add,map_smul,hf T]
    rfl
  have hi := mem_type_of_intertwiner (C := C) (F.representation d) δ φ hφ y
  have hw'' : φ y = f w := congrArg f hb
  rw [hw''] at hi
  exact hi

end UnitaryMatrixCoordinates

end ClassicalFPP
