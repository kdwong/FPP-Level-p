import AlgebraicFPP.CompactCartanRoots
import ClassicalFPP.CompactTypeHighestComparison

/-! Highest-weight comparison for simple actions of the compact Lie algebra. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace CompactWeightData
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (D : CompactWeightData P)
  (hD : D.HasKillingNorm)

local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement

include hD

theorem compact_character_positive (ℓ : P.k →ₗ⁅ℂ⁆ ℂ) (Y : 𝔫) : ℓ Y.val = 0 := by
  suffices h : (𝔫).toSubmodule ≤ LinearMap.ker ℓ.toLinearMap from h Y.property
  change (⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a D.positiveElement).re),
    rootSpace D.h (a : D.h → ℂ)).toSubmodule ≤ _
  rw [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ ?_
  rw [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun ha X hX ↦ ?_
  have h := congrArg ℓ (D.compact_root_action hD a hX D.positiveElement)
  rw [ℓ.map_lie,Ring.lie_def,mul_comm,sub_self,map_smul,smul_eq_mul] at h
  have hn : a D.positiveElement ≠ 0 := fun e ↦ (ne_of_gt ha) (congrArg Complex.re e)
  exact (mul_eq_zero.mp h.symm).resolve_left hn

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The comparison on the compact Lie algebra permits either action
to be translated by a scalar character before integration. -/
theorem compact_equiv_of_highest
    (ρ : P.k →ₗ⁅ℂ⁆ Module.End ℂ V) (π : P.k →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : letI := LieRingModule.compLieHom V ρ
          letI := LieModule.compLieHom V ρ
          LieModule.IsIrreducible ℂ P.k V)
    (hπ : letI := LieRingModule.compLieHom W π
          letI := LieModule.compLieHom W π
          LieModule.IsIrreducible ℂ P.k W)
    (ξ : Module.Dual ℂ D.h)
    (hv : ∃ v, v ≠ 0 ∧ (∀ T : D.h, ρ T.val v = ξ T • v) ∧ ∀ Y : 𝔫, ρ Y.val v = 0)
    (hw : ∃ w, w ≠ 0 ∧ (∀ T : D.h, π T.val w = ξ T • w) ∧ ∀ Y : 𝔫, π Y.val w = 0) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ X v, e (ρ X v) = π X (e v) := by
  letI := LieRingModule.compLieHom V ρ
  letI := LieModule.compLieHom V ρ
  letI := LieRingModule.compLieHom W π
  letI := LieModule.compLieHom W π
  letI : LieModule.IsIrreducible ℂ P.k V := hρ
  letI : LieModule.IsIrreducible ℂ P.k W := hπ
  let ι : P.k →ₗ⁅ℂ⁆ P.k := LieHom.id
  have hi : Function.Injective ι := fun _ _ e ↦ e
  have hq : D.h ≤ ι.range := fun Y _ ↦ ⟨Y,rfl⟩
  let n := (positiveRootSubalgebra D.h (-D.positiveElement)).comap ι
  let b := (nonnegativeRootSubalgebra D.h D.positiveElement).comap ι
  have hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤ :=
    rootTriangular_comap_sup_eq_top D.h D.positiveElement ι hi hq
  have hn := negativeRoot_comap_le_eigenspaces D.h D.positiveElement ι hi hq
    (fun a _ hx ↦ D.compact_root_action hD a hx D.positiveElement)
    D.positiveElement.val rfl
  obtain ⟨v,hv,hvc,hvp⟩ := hv
  obtain ⟨w,hw,hwc,hwp⟩ := hw
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a D.positiveElement).re = 0) : a = 0 := by
    by_contra hz
    let α : LieModule.Weight ℂ D.h P.k := ⟨a,ha⟩
    have hα : α.IsNonZero := fun hh ↦ hz (DFunLike.coe_injective hh)
    exact D.regular ⟨α,by simpa [LieSubalgebra.root] using hα⟩ he
  have hb : ∀ Y ∈ b, ∃ c : ℂ, ρ Y v = c • v ∧ π Y w = c • w := by
    intro Y hY
    have hy : Y ∈ (nonnegativeRootSubalgebra D.h D.positiveElement).toSubmodule := hY
    rw [nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement hreg] at hy
    obtain ⟨Z,hZ,U,hU,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨ξ ⟨Z,hZ⟩,?_,?_⟩
    · rw [map_add,LinearMap.add_apply,show ρ U v = 0 from hvp ⟨U,hU⟩,add_zero]
      exact hvc ⟨Z,hZ⟩
    rw [map_add,LinearMap.add_apply,show π U w = 0 from hwp ⟨U,hU⟩,add_zero]
    exact hwc ⟨Z,hZ⟩
  obtain ⟨e,_⟩ := exists_lieModuleEquiv_of_same_highestWeight n b hspan D.positiveElement.val
    (fun a : {a : Module.Dual ℂ D.h // 0 < (a D.positiveElement).re} ↦ a.1 D.positiveElement)
    (fun a ↦ a.property) hn (ξ D.positiveElement) v w hv hw
    (hvc D.positiveElement) (hwc D.positiveElement) hb
  exact ⟨e.toLinearEquiv,fun Y x ↦ e.map_lie Y x⟩

end CompactWeightData

end ClassicalFPP
