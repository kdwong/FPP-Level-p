import ClassicalFPP.DerivedCentralWeight
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.ConnectedLieSubspaces

/-! A compact highest weight vanishing on the compact coroots is a
character. The center of the compact Lie algebra is retained throughout. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactWeightData
open ClassicalFPP.RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} (D : CompactWeightData P)
local notation "K" => P.k
local notation "S" => derivedSeries ℂ K 1
local notation "b" => D.h.comap (S).incl
local notation "ι" => PositiveCartan.derivedCartanIncl D.h

private local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical
private local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
private local instance : IsKilling ℂ S := isKilling_derivedSeries

/-- The compact coroots span the Cartan subalgebra of the derived ideal. -/
theorem zero_on_derived_cartan (ν : Module.Dual ℂ D.h)
    (h : ∀ α, ν (D.coroot α) = 0) : ν.comp (ι) = 0 := by
  obtain ⟨_,e,he,_⟩ := PositiveCartan.exists_derivedElement_rootComparison D.h D.positiveElement
  apply LinearMap.ext_on_range
    (RootPairing.IsRootSystem.span_coroot_eq_top (P := IsKilling.rootSystem (b)))
  intro β
  obtain ⟨α,rfl⟩ := e.surjective β
  change ν (ι (IsKilling.coroot (e α).val)) = 0
  rw [← D.coroot_eq_derivedCoroot α _ (he α)]
  exact h α

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- An irreducible rational type of a connected compact group has
dimension one if its highest weight pairs trivially with every compact
coroot. No semisimplicity of the compact Lie algebra is assumed. -/
theorem dim_eq_one_of_zero_on_coroots [P.pairCoordinates.Presentation]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    {τ : CompactType A} {ν : Module.Dual ℂ D.h} (hτ : D.IsHighestWeight τ ν)
    (h : ∀ α, ν (D.coroot α) = 0) : τ.dim = 1 := by
  let T := P.compactTypeGKModule hA τ
  let _ := τ.action
  let a : P.k →ₗ⁅ℂ⁆ Module.End ℂ (Fin τ.dim → ℂ) := P.compactRationalAction τ.action
  let _ : LieRingModule P.k (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ a
  let _ : LieModule ℂ P.k (Fin τ.dim → ℂ) := LieModule.compLieHom _ a
  let _ : LieModule.IsIrreducible ℂ P.k (Fin τ.dim → ℂ) :=
    P.compactType_lieIrreducible_of_connected hA T hK (P.compactTypeGKModule_irreducible hA τ)
  obtain ⟨v,hv,hc,hn⟩ := (P.compactTypeGKModule_highest_iff hA D τ ν).mp hτ
  have hz : ∀ z ∈ center ℂ P.k, ∃ c : ℂ, ⁅z,v⁆ = c • v := by
    intro z hz
    let Y : D.h := ⟨z,center_le_of_isCartanSubalgebra D.h hz⟩
    exact ⟨ν Y,hc Y⟩
  let _ : LieModule.IsIrreducible ℂ (S) (Fin τ.dim → ℂ) :=
    derived_irreducible_of_central_weight hv hz
  obtain ⟨H,e,he,heH⟩ := PositiveCartan.exists_derivedElement_rootComparison D.h D.positiveElement
  have hreg (β : (b).root) : (β.val H).re ≠ 0 := by
    obtain ⟨α,rfl⟩ := e.surjective β
    rw [heH]
    exact D.regular α
  have hv' : IsHighestWeightVector (b) (positiveRootSubalgebra (b) H) 0 v := by
    refine ⟨hv,(LieModule.mem_weightSpace _ _).mpr ?_,?_⟩
    · intro Y
      have hy : ν (ι Y) = 0 := LinearMap.congr_fun (D.zero_on_derived_cartan ν h) Y
      exact (hc (ι Y)).trans (congrArg (fun c : ℂ ↦ c • v) hy)
    intro X hX
    have hx : (X : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement := by
      rw [← PositiveCartan.derivedPositive_map_eq D.h D.positiveElement H e he heH]
      exact ⟨X,hX,rfl⟩
    exact hn ⟨X.val,hx⟩
  obtain ⟨E,_⟩ := exists_linearEquiv_of_highestWeight_zero (b) H hreg v hv'
  simpa using E.finrank_eq

end ClassicalFPP.CompactWeightData
