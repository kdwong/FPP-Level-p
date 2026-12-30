import ClassicalFPP.LeviHighestWeightComparison
import ClassicalFPP.BottomLayerResidualShift

/-! Comparison of simple compact Levi differentials with a common highest weight. -/
noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false
universe u v w
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B

/-- Highest weight for an action of the Lie algebra of the compact
Levi, without assuming rationality of the action. -/
def TangentHighest (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V) (ξ : C.Weight) : Prop :=
  ∃ v : V, v ≠ 0 ∧ (∀ T, ρ (C.tangent T) v = ξ T • v) ∧
    ∀ Y, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl → ρ Y v = 0

/-- In particular the comparison applies before a scalar Lie character
has been integrated to a rational character. -/
theorem equiv_of_tangent_highest
    (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V) (π : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : letI := LieRingModule.compLieHom V ρ
          letI := LieModule.compLieHom V ρ
          LieModule.IsIrreducible ℂ (𝔨) V)
    (hπ : letI := LieRingModule.compLieHom W π
          letI := LieModule.compLieHom W π
          LieModule.IsIrreducible ℂ (𝔨) W)
    (ξ : C.Weight) (hv : C.TangentHighest ρ ξ) (hw : C.TangentHighest π ξ) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ Y v, e (ρ Y v) = π Y (e v) := by
  letI := LieRingModule.compLieHom V ρ
  letI := LieModule.compLieHom V ρ
  letI := LieRingModule.compLieHom W π
  letI := LieModule.compLieHom W π
  letI : LieModule.IsIrreducible ℂ (𝔨) V := hρ
  letI : LieModule.IsIrreducible ℂ (𝔨) W := hπ
  let ι := (Q.compactLieAtLeviGroup C.ambientPoints).inclusion
  have hi : Function.Injective ι := C.compactInclusion_injective
  letI : FiniteDimensional ℂ (𝔨) := Module.Finite.of_injective ι.toLinearMap hi
  have hcart (H : D.h) : ι (C.tangent H) = (H : P.k) := by
    apply Subtype.ext
    exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) _).trans
      ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (C.tangent_eq H))
  have hq : D.h ≤ ι.range := fun H hH ↦ ⟨C.tangent ⟨H, hH⟩, hcart ⟨H, hH⟩⟩
  let n := (positiveRootSubalgebra D.h (-D.positiveElement)).comap ι
  let b := (nonnegativeRootSubalgebra D.h D.positiveElement).comap ι
  have hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤ :=
    rootTriangular_comap_sup_eq_top D.h D.positiveElement ι hi hq
  have hn := negativeRoot_comap_le_eigenspaces D.h D.positiveElement ι hi hq
    (fun a _ hx ↦ C.compactRootSpace_lie_eq_smul a hx D.positiveElement)
    (C.tangent D.positiveElement) (hcart D.positiveElement)
  obtain ⟨v₀, hv₀, hvc, hvp⟩ := hv
  obtain ⟨w₀, hw₀, hwc, hwp⟩ := hw
  have hp (Y : AlgebraicGroupLieAlgebra ℂ B)
      (hY : ι Y ∈ positiveRootSubalgebra D.h D.positiveElement) :
      ρ Y v₀ = 0 ∧ π Y w₀ = 0 := by
    have hy : Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl :=
      ⟨ι Y, hY, DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) Y⟩
    exact ⟨hvp Y hy, hwp Y hy⟩
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a D.positiveElement).re = 0) : a = 0 := by
    by_contra hz
    let α : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hα : α.IsNonZero := fun hh ↦ hz (DFunLike.coe_injective hh)
    exact D.regular ⟨α, by simpa [LieSubalgebra.root] using hα⟩ he
  have hb : ∀ Y ∈ b, ∃ c : ℂ,
      ρ Y v₀ = c • v₀ ∧ π Y w₀ = c • w₀ := by
    intro Y hY
    have hsum := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement hreg
    have hy : ι Y ∈ (nonnegativeRootSubalgebra D.h D.positiveElement).toSubmodule := hY
    obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (hsum ▸ hy)
    let T : D.h := ⟨A, hA⟩
    have hpos : ι (Y - C.tangent T) = B := by
      rw [map_sub, hcart]
      change ι Y - A = B
      rw [← he]
      abel
    have hzero := hp (Y - C.tangent T) (hpos.symm ▸ hB)
    have hYeq : Y = C.tangent T + (Y - C.tangent T) := by abel
    refine ⟨ξ T, ?_, ?_⟩
    · rw [hYeq, map_add, LinearMap.add_apply, hvc, hzero.1, add_zero]
    · rw [hYeq, map_add, LinearMap.add_apply, hwc, hzero.2, add_zero]
  obtain ⟨e,_⟩ := exists_lieModuleEquiv_of_same_highestWeight n b hspan (C.tangent D.positiveElement)
    (fun a : {a : Module.Dual ℂ D.h // 0 < (a D.positiveElement).re} ↦ a.1 D.positiveElement)
    (fun a ↦ a.property) hn (ξ D.positiveElement) v₀ w₀ hv₀ hw₀
    (hvc D.positiveElement) (hwc D.positiveElement) hb
  exact ⟨e.toLinearEquiv,fun Y v ↦ e.map_lie Y v⟩

end ClassicalFPP.BottomLayerCartan
