import AlgebraicFPP.UnitaryLowestGrade
import AlgebraicFPP.UnitaryFactorsAction
import AlgebraicFPP.PieriTensorEntries
import AlgebraicFPP.PieriCorner

/-! Coefficients of a tensor map on the original compact group. -/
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
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

/-- The raised row has label true. In the original order the top row
has label false. -/
def raisedRow (p q : ℕ) (r : Bool) (i : Fin (p+q)) : Bool :=
  decide ((!(row p q i)) = r)

def CompactCoefficients (C : UnitaryMatrixCoordinates F) (τ σ : CompactType A)
    (b : (I) → (I) → (Vᶜ σ) →ₗ[ℂ] (Vᶜ τ)) : Prop :=
  ∀ (T : K) (i j : I), C.compactMatrixMap T = single i j 1 →
    Coefficient b (typeLie τ T) (typeLie σ T) i j

variable (C)

theorem compact_unit_row (T : K) (i j : I) (he : C.compactMatrixMap T = single i j 1) :
    row p q i = row p q j := by
  have h := (C.compactMatrixMap_range _).mp ⟨T,he⟩
  by_contra hn
  have e := h i j hn
  simp at e

theorem compact_unit (i j : I) (hr : row p q i = row p q j) :
    ∃ T : K, C.compactMatrixMap T = single i j 1 :=
  (C.compactMatrixMap_range _).mpr (single_compact i j hr 1)

theorem compact_extension {E : Type} [AddCommGroup E] [Module ℂ E]
    (f : (K) →ₗ[ℂ] E) (h : ∀ (T : K) (i j : I),
      C.compactMatrixMap T = single i j 1 → f T = 0) (T : K) : f T = 0 := by
  apply LinearMap.mem_ker.mp
  apply mem_of_matrix_units C.compactMatrixMap C.compactMatrixMap_injective
  intro i j hij
  have hr : row p q i = row p q j := by
    by_contra hn
    exact hij ((C.compactMatrixMap_range _).mp ⟨T,rfl⟩ i j hn)
  obtain ⟨D,hd⟩ := C.compact_unit i j hr
  exact ⟨D,LinearMap.mem_ker.mpr (h D i j hd),hd⟩

variable {C}
theorem CompactCoefficients.injective (h : C.CompactCoefficients τ σ b)
    (hn : ∃ u v y, b u v y ≠ 0) : JointlyInjective b := by
  intro x hx
  by_contra he
  let S : Submodule ℂ (Vᶜ σ) := ⨅ i, ⨅ j, LinearMap.ker (b i j)
  have hs (y) : y ∈ S ↔ ∀ i j, b i j y = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker]
  have hstable (T : K) (y : Vᶜ σ) (hy : y ∈ S) : typeLie σ T y ∈ S := by
    rw [hs] at hy ⊢
    intro u v
    let f := (b u v).comp ((LinearMap.applyₗ (R := ℂ) y).comp (typeLie σ).toLinearMap)
    change f T = 0
    refine C.compact_extension f ?_ T
    intro T i j hT
    change b u v (typeLie σ T y) = 0
    rw [h T i j hT u v y]
    simp [hy]
  obtain ⟨u,v,y,hy⟩ := hn
  exact hy ((hs y).mp (C.compact_generates σ x he S ((hs x).mpr hx) hstable y) u v)

end UnitaryMatrixCoordinates

end ClassicalFPP
