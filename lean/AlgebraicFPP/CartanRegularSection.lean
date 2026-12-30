import AlgebraicFPP.CartanCharacterReduction
import ClassicalFPP.CartanEigenspaces

/-! The tangent space to the compact orbit at a semisimple noncompact element. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "A₁" => ℂ ⊗[ℝ] A
open SectionSix

private theorem eigenspaces_ker_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (h : (⨆ r : ℝ, T.eigenspace (r:ℂ)) = ⊤) :
    LinearMap.ker T ⊔ LinearMap.range T = ⊤ := by
  apply top_unique
  rw [← h]
  refine iSup_le fun r v hv ↦ ?_
  have he := Module.End.mem_eigenspace_iff.mp hv
  by_cases hr : (r:ℂ) = 0
  · rw [hr,zero_smul] at he
    exact Submodule.mem_sup_left (LinearMap.mem_ker.mpr he)
  exact Submodule.mem_sup_right ⟨(r:ℂ)⁻¹ • v,by rw [map_smul,he,inv_smul_smul₀ hr]⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- If the centralizer of $H$ is spanned by compact elements and the section,
the section and the tangent space of the compact orbit span the noncompact summand. -/
theorem cartan_regular_section (φ : W →ₗ[ℂ] (𝔤)) (hφ : ∀ w, φ w ∈ P.p)
    (H : 𝔤) (hH : H ∈ P.p)
    (hs : (⨆ r : ℝ, (ad ℂ (𝔤) H).eigenspace (r:ℂ)) = ⊤)
    (hc : ∀ Z, ⁅H,Z⁆ = 0 → ∃ U ∈ P.k, ∃ y, Z = U + φ y)
    (X : 𝔤) (hX : X ∈ P.p) :
    ∃ y, ∃ D, X = φ y + ⁅P.inclusion D,H⁆ := by
  let B := ad ℂ (𝔤) H
  have hx : X ∈ LinearMap.ker B ⊔ LinearMap.range B := by
    rw [eigenspaces_ker_range B hs]
    trivial
  obtain ⟨Z,hZ,_,⟨V,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨U,hU,y,hy⟩ := hc Z (LinearMap.mem_ker.mp hZ)
  have hv : V ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
  obtain ⟨K,hK,Y,hY,hv⟩ := Submodule.mem_sup.mp hv
  have hk : -K ∈ P.inclusion.range := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact P.k.neg_mem hK
  obtain ⟨D,hD⟩ := hk
  have h₁ : ⁅H,Y⁆ ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed]
    rw [LieEquiv.map_lie,P.complexificationTheta_neg hH,P.complexificationTheta_neg hY,
      neg_lie,lie_neg,neg_neg]
  have h₂ : ⁅P.inclusion D,H⁆ = B K := by
    change ⁅P.inclusion D,H⁆ = ⁅H,K⁆
    change P.inclusion D = -K at hD
    rw [hD,neg_lie,← lie_skew H K]
  have h₃ : X - (φ y + ⁅P.inclusion D,H⁆) = U + B Y := by
    rw [h₂,← he,hy,← hv,map_add]
    abel
  refine ⟨y,D,sub_eq_zero.mp ?_⟩
  apply Submodule.disjoint_def.mp P.isCompl_k_p.disjoint
  · rw [h₃]
    exact P.k.add_mem hU h₁
  exact P.p.sub_mem hX (P.p.add_mem (hφ y) (cartan_noncompact_stable P D H hH))

end ClassicalFPP.ABPTV
