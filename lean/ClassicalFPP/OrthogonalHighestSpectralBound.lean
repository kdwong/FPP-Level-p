import ClassicalFPP.HighestGradingCoinvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicHighestWeights

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module LieModule Langlands.RealCoveringGroups
open scoped BigOperators

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

variable {J V : Type*} [Fintype J] [DecidableEq J]
  (opp : J → J) (ho : Function.Involutive opp)

local notation "𝔤[" σ "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix σ)

variable [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤[opp] V] [lieV : LieModule ℂ 𝔤[opp] V]

include ho lieV

/-- The usual diagonal eigenvector and positive-root annihilation conditions give a Borel eigenline. -/
theorem orthogonal_borel_eigenline_of_highest
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (v : V)
    (hd : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v)
    (hp : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0) :
    ∀ Y ∈ orthogonalPairingBorel opp h, ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
  intro Y hY
  let a (i : J) := (Y : Matrix J J ℂ) i i
  have ha (i : J) : a (opp i) = -a i :=
    (mem_orthogonalPairingLieAlgebra_iff opp ho _).mp Y.property i i
  let D := orthogonalPairingDiagonal opp ho a ha
  let H : 𝔤[opp] := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
    intro i; rw [hh, Complex.ofReal_neg])
  let β (p : {p : J × J // h p.2 < h p.1}) : ℂ := (h p.val.1 : ℂ) - (h p.val.2 : ℂ)
  have hβ (p : {p : J × J // h p.2 < h p.1}) : 0 < (β p).re := by
    simpa only [β, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
  let f : 𝔤[opp] →ₗ[ℂ] V :=
    { toFun := fun X ↦ ⁅X, v⁆
      map_add' := fun X Z ↦ add_lie X Z v
      map_smul' := fun c X ↦ smul_lie c X v }
  have hle : (⨆ p, (LieModule.toEnd ℂ 𝔤[opp] 𝔤[opp] H).eigenspace (β p)) ≤ LinearMap.ker f :=
    iSup_le fun p ↦ orthogonalPairing_positive_eigenspace_le_ker opp ho h hh f hp (β p) (hβ p)
  have hm : Y - D ∈ ⨆ p, (LieModule.toEnd ℂ 𝔤[opp] 𝔤[opp] H).eigenspace (β p) :=
    orthogonalPairingBorel_sub_diagonal_le_iSup_eigenspace (hopp := ho) opp h hh hinj hY
  have he : ⁅Y - D, v⁆ = 0 := LinearMap.mem_ker.mp (hle hm)
  obtain ⟨c, hc⟩ := hd a ha
  refine ⟨c, ?_⟩
  rwa [sub_lie, hc, sub_eq_zero] at he

omit lieV in
/-- Negative root directions have their actual weights for any antisymmetric diagonal. -/
theorem orthogonal_negative_le_diagonal_eigenspaces
    (h g : J → ℝ) (hg : ∀ i, g (opp i) = -g i) :
    let G : 𝔤[opp] := orthogonalPairingDiagonal opp ho (fun i ↦ (g i : ℂ)) (by
      intro i; rw [hg, Complex.ofReal_neg])
    (orthogonalPairingNegative opp h).toSubmodule ≤
      ⨆ p : {p : J × J // h p.1 < h p.2},
        (LieModule.toEnd ℂ 𝔤[opp] 𝔤[opp] G).eigenspace ((g p.val.1 : ℂ) - (g p.val.2 : ℂ)) := by
  intro G
  let U := ⨆ p : {p : J × J // h p.1 < h p.2},
    (LieModule.toEnd ℂ 𝔤[opp] 𝔤[opp] G).eigenspace ((g p.val.1 : ℂ) - (g p.val.2 : ℂ))
  intro A hA
  have ha : ∀ i j, h j ≤ h i → (A : Matrix J J ℂ) i j = 0 := hA
  have hs : (2 : ℂ)⁻¹ • ∑ i, ∑ j, (A : Matrix J J ℂ) i j •
      orthogonalPairingRootVector opp ho i j ∈ U := by
    apply U.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    by_cases hij : h i < h j
    · apply U.smul_mem
      apply le_iSup (fun p : {p : J × J // h p.1 < h p.2} ↦
        (LieModule.toEnd ℂ 𝔤[opp] 𝔤[opp] G).eigenspace ((g p.val.1 : ℂ) - (g p.val.2 : ℂ))) ⟨(i, j), hij⟩
      exact Module.End.mem_eigenspace_iff.mpr (lie_orthogonalPairingDiagonal_rootVector opp ho _ _ i j)
    · rw [ha i j (le_of_not_gt hij), zero_smul]
      exact U.zero_mem
  rwa [← orthogonalPairing_eq_sum_rootVectors opp ho A] at hs

/-- Every diagonal eigenvalue is bounded above by the highest weight on a dominant diagonal. -/
theorem orthogonal_highest_diagonal_weight_upper [LieModule.IsIrreducible ℂ 𝔤[opp] V]
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (g : J → ℝ) (hg : ∀ i, g (opp i) = -g i)
    (hmono : ∀ i j, h i < h j → g i ≤ g j)
    (v : V) (hv : v ≠ 0)
    (hd : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v)
    (hp : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0)
    (z u : ℂ) (w : V) (hw : w ≠ 0) :
    let G : 𝔤[opp] := orthogonalPairingDiagonal opp ho (fun i ↦ (g i : ℂ)) (by
      intro i; rw [hg, Complex.ofReal_neg])
    ⁅G, v⁆ = z • v → ⁅G, w⁆ = u • w → u.re ≤ z.re := by
  intro G hvG hwG
  let α (p : {p : J × J // h p.1 < h p.2}) : ℂ := (g p.val.2 : ℂ) - (g p.val.1 : ℂ)
  have hα (p : {p : J × J // h p.1 < h p.2}) : 0 ≤ (α p).re := by
    simpa only [α, Complex.sub_re, Complex.ofReal_re] using sub_nonneg.mpr (hmono _ _ p.property)
  have hn : (orthogonalPairingNegative opp h).toSubmodule ≤
      ⨆ p, (LieModule.toEnd ℂ 𝔤[opp] 𝔤[opp] G).eigenspace (-α p) := by
    simpa only [α, neg_sub] using orthogonal_negative_le_diagonal_eigenspaces opp ho h g hg
  exact realPart_le_of_nonnegative_lowering_weights _ _ (orthogonalPairingNegative_sup_borel opp h hh)
    G α hn z v hv hvG (orthogonal_borel_eigenline_of_highest opp ho h hh hinj v hd hp) hα u w hw hwG

end ClassicalFPP
