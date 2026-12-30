import ClassicalFPP.SectionNineRealWeights
import ClassicalFPP.RestrictedPositiveRootMultiplicity

/-! The compact reflection changing the signs of two equal coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) {m N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {μ τ : Fin N → ℕ}

namespace TypeBD.Matrices
variable (M : Matrices D (m+1) false)
open Rows TypeC

attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta
local notation "I" => Fin false.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)

theorem compact_sum_root {a b : Fin (m+1)} (hab : a ≠ b) :
    ∃ α : D.h.root, α.1.toLinear = weight M.q (axis a + axis b) := by
  let i : I := .inr (.inl a)
  let j : I := .inr (.inr b)
  obtain ⟨X,hX⟩ := M.units i j (by simp [i,j])
  let Y := X + θ X
  have hk : Y ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed P Y]
    unfold Y
    rw [map_add,parabolic_complexTheta_involutive (P := P) X,add_comm]
  have hn : Y ≠ 0 := by
    intro he
    have hf : M.phi Y i j = 0 := by rw [he,map_zero]; rfl
    simp only [Y,map_add,Matrix.add_apply,M.theta,hX] at hf
    simp [i,j,opposite,hab,Ne.symm hab] at hf
  have hz : weight M.q (axis a + axis b) ≠ 0 := by
    intro h
    have ht := LinearMap.congr_fun h (M.q.symm (fun _ ↦ 1))
    rw [map_add,LinearMap.add_apply,M.axis_eval,M.axis_eval,LinearEquiv.apply_symm_apply] at ht
    norm_num at ht
  refine exists_root_of_nonzero_root_eigenvector D.h _ hz ⟨Y,hk⟩
    (fun h ↦ hn (congrArg Subtype.val h)) fun T ↦ ?_
  have he : weight M.q (axis a + axis b) T = entries (M.q T) i - entries (M.q T) j := by
    rw [map_add,LinearMap.add_apply,M.axis_eval,M.axis_eval]
    simp [i,j,entries]
  have hb : ⁅(T.val.val : 𝔤),X⁆ = weight M.q (axis a + axis b) T • X := by
    apply M.injective
    ext k l
    rw [M.bracket,map_smul,Matrix.smul_apply,smul_eq_mul,hX,he]
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l; rfl
      simp [Ne.symm hl]
    simp [Ne.symm hk]
  have hh := congrArg (θ) hb
  rw [LieEquiv.map_lie,(cartan_compact_iff_complexTheta_fixed P _).mp T.val.property,
    map_smul] at hh
  apply Subtype.ext
  change LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g₀) T.val.val (X + θ X) = _ • (X + θ X)
  rw [map_add,smul_add]
  exact congrArg₂ (· + ·) hb hh

theorem sum_coroot {a b : Fin (m+1)} (hab : a ≠ b)
    (α : D.h.root) (he : α.1.toLinear = weight M.q (axis a + axis b)) (k) :
    M.q (D.coroot α) k = (if k = a then 1 else 0) + if k = b then 1 else 0 := by
  obtain ⟨d,hd⟩ := M.traceCoordinates.coroot_line α (a := axis a + axis b) he
  change ∀ i, M.q (D.coroot α) i = d * ((axis a + axis b) i : ℂ) at hd
  have hz := D.coroot_normalized α
  change (α.1.toLinear : Module.Dual ℂ D.h) (D.coroot α) = _ at hz
  rw [he,map_add,LinearMap.add_apply,M.axis_eval,M.axis_eval,hd,hd] at hz
  simp [hab,Ne.symm hab] at hz
  have h₁ : d = 1 := by linear_combination hz / 2
  rw [hd,h₁,one_mul]
  simp only [Pi.add_apply,axis_apply]
  split_ifs <;> simp

include C in
theorem reflect_sum [FiniteDimensional ℂ V] (ρ : P.k →ₗ⁅ℂ⁆ Module.End ℂ V)
    {a b : Fin (m+1)} (hab : a ≠ b)
    (H Y : D.h) (he : ∀ k, M.q Y k = M.q H k -
      (M.q H a + M.q H b) * ((if k = a then 1 else 0) + if k = b then 1 else 0)) :
    ∃ U : (Module.End ℂ V)ˣ, ρ Y.val * (U : Module.End ℂ V) =
      (U : Module.End ℂ V) * ρ H.val := by
  obtain ⟨α,hα⟩ := M.compact_sum_root hab
  obtain ⟨U,hU⟩ := C.compactRoot_reflection_representation_intertwiner ρ α
  have hy : Y = H - α.1 H • D.coroot α := by
    apply M.q.injective
    funext k
    rw [he,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,M.sum_coroot hab α hα]
    congr 2
    change _ = (α.1.toLinear : Module.Dual ℂ D.h) H
    rw [hα,map_add,LinearMap.add_apply,M.axis_eval,M.axis_eval]
  rw [hy]
  exact ⟨U,hU H⟩

end TypeBD.Matrices
end ClassicalFPP.SectionNine
