import ClassicalFPP.SectionSevenCartanTests
import ClassicalFPP.SectionSevenReductiveTensor

/-! A sufficient condition for occurrence in a compact tensor
product using the original compact coroot normalization. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2850
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)

local notation "K" => P.k
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "pos" => positiveRootSubalgebra D.h D.positiveElement

local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical
local notation "S" => derivedSeries ℂ K 1
local notation "b" => D.h.comap (S).incl
local notation "inclD" => PositiveCartan.derivedCartanIncl D.h
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
local instance : IsKilling ℂ S := isKilling_derivedSeries

variable {M E : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [LieRingModule P.k M] [LieModule ℂ P.k M]
  [AddCommGroup E] [Module ℂ E] [LieRingModule P.k E] [LieModule ℂ P.k E]

theorem compact_highest_tensor_of_tests
    {χ ν : Module.Dual ℂ D.h} {v : M} (hv : IsHighestWeightVector D.h (pos) χ v)
    {u : E} (hu : u ≠ 0) (hw : ∀ Y : D.h, ⁅(Y : K),u⁆ = ν Y • u)
    (tests : CartanTests D χ ν E) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector D.h (pos) (χ + ν) t := by
  obtain ⟨Hₛ,e,he,heH⟩ := PositiveCartan.exists_derivedElement_rootComparison D.h D.positiveElement
  let C : PositiveCartan S := ⟨(b),Hₛ,fun β ↦ by
    obtain ⟨α,rfl⟩ := e.surjective β
    rw [heH]
    exact D.regular α⟩
  have hp := positive_derived D.h D.positiveElement Hₛ e he heH
  refine reductive_tensor D.h D.positiveElement C (inclD) (fun _ ↦ rfl) ?_ hp hv hu hw ?_
  · intro Y
    obtain ⟨z,hz,d,hd,hs⟩ := exists_mem_center_add_mem_cartan_comap D.h (S)
      center_sup_derived_toSubmodule Y
    exact ⟨⟨z,center_le_of_isCartanSubalgebra D.h hz⟩, ⟨d,hd⟩,hz, Subtype.ext hs⟩
  intro β
  obtain ⟨α,rfl⟩ := e.surjective β
  change 0 < ((e α).1 Hₛ).re → _
  rw [heH]
  intro ha
  exact root_power_of_tests D hw tests α ha (e α) (he α)

theorem compact_highest_tensor
    {χ ν : Module.Dual ℂ D.h} {v : M} (hv : IsHighestWeightVector D.h (pos) χ v)
    {u : E} (hu : u ≠ 0) (hw : ∀ Y : D.h, ⁅(Y : K),u⁆ = ν Y • u)
    (bounds : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      0 ≤ ((χ + ν) (D.coroot α)).re ∧
      ∀ (t : ℂ) (w : E), w ≠ 0 → ⁅(D.coroot α : K),w⁆ = t • w →
        t.re < (χ (D.coroot α)).re + 2) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector D.h (pos) (χ + ν) t := by
  exact compact_highest_tensor_of_tests D hv hu hw (cartanTests_of_bounds D bounds)

end ClassicalFPP.SectionSeven
