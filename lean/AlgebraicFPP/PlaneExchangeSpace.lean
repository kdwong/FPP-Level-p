import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeCorner
import ClassicalFPP.ConjugateCartanGrading

/-! The nilradical of an exchange, in either order. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing


theorem transpose_action (x : Mat) : ⁅M,xᵀ⁆ = -(⁅M,x⁆)ᵀ := by
  ext i j
  rw [split_action,neg_apply,transpose_apply,transpose_apply,split_action,
    Complex.ofReal_sub,Complex.ofReal_sub]
  ring

theorem exchange_square (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ c : Square →ₗ[ℂ] Mat, Function.Injective c ∧
    (∀ v, ⁅σ • M,c v⁆ = (2:ℂ) • c v) ∧
    ∀ z : ℂ, 0 < z.re → ∀ w : Mat, ⁅σ • M,w⁆ = z • w → w ∈ LinearMap.range c := by
  rcases hσ with rfl|rfl
  · simp only [one_smul]
    exact ⟨corner,corner_injective,corner_grading,fun _ ↦ corner_surj⟩
  let T := transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ
  refine ⟨T.toLinearMap.comp corner,T.injective.comp corner_injective,?_,?_⟩
  · intro v
    change ⁅(-1:ℂ) • M,(corner v)ᵀ⁆ = (2:ℂ) • (corner v)ᵀ
    rw [neg_smul,one_smul,neg_lie,transpose_action,neg_neg,corner_grading,transpose_smul]
  · intro z hz w hw
    rw [neg_smul,one_smul,neg_lie] at hw
    obtain ⟨a,ha⟩ := corner_surj hz wᵀ (by rw [transpose_action,← transpose_neg,hw,transpose_smul])
    exact ⟨a,show (corner a)ᵀ = w by rw [ha,transpose_transpose]⟩


variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

theorem exchange_space (H : g) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (j : Mat →ₗ⁅ℂ⁆ g) (hj : Function.Injective j) (he : H = j (σ • M))
    (hs : ∀ X, ⁅H,X⁆ ∈ LinearMap.range j.toLinearMap) :
    finrank ℂ (positiveAdjointSpace H) = 4 ∧
      ∀ X ∈ positiveAdjointSpace H, ⁅H,X⁆ = (2:ℂ) • X := by
  obtain ⟨c,hi,hc,hm⟩ := exchange_square σ hσ
  let u := j.toLinearMap.comp c
  have ha (x : Square) : ⁅H,u x⁆ = (2:ℂ) • u x := by
    change ⁅H,j (c x)⁆ = (2:ℂ) • j (c x)
    rw [he,← LieHom.map_lie,hc,map_smul]
  have hle : positiveAdjointSpace H ≤ LinearMap.range u := by
    refine iSup_le fun z ↦ iSup_le fun hz X hX ↦ ?_
    have hu : ⁅H,X⁆ = z • X := End.mem_eigenspace_iff.mp hX
    have hn : z ≠ 0 := by intro e; rw [e,Complex.zero_re] at hz; exact lt_irrefl _ hz
    have hy := Submodule.smul_mem _ z⁻¹ (hs X)
    rw [hu,inv_smul_smul₀ hn] at hy
    obtain ⟨w,(hw : j w = X)⟩ := hy
    subst X
    obtain ⟨p,rfl⟩ := hm z hz w (hj (by rw [LieHom.map_lie,← he,hu,map_smul]))
    exact ⟨p,rfl⟩
  have hu : positiveAdjointSpace H = LinearMap.range u := by
    apply le_antisymm hle
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_iSup_of_mem (2:ℂ) (Submodule.mem_iSup_of_mem
      (by norm_num : 0 < (2:ℂ).re) (End.mem_eigenspace_iff.mpr (ha x)))
  rw [hu]
  constructor
  · rw [← (LinearEquiv.ofInjective u (hj.comp hi)).finrank_eq]
    norm_num [Square,Module.finrank_matrix]
  · rintro _ ⟨x,rfl⟩
    exact ha x

#print axioms exchange_space
end ClassicalFPP.SectionSeven.PlaneExchange
