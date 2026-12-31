import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLineBlocks
import AlgebraicFPP.PlaneMatrixChambers

/-! Simultaneous decomposition for real split generators of equal multiplicity. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "G" => ℂ ⊗[ℝ] g

namespace PairedLines
variable {r : ℕ} {T J : Type} [Fintype T] [Nonempty T] [Fintype J] [DecidableEq J]
  (R : PairedLines (Fin r × T) J)

theorem simultaneous (L : (G) →ₗ⁅ℂ⁆ Matrix J J ℂ) (hl : Function.Injective L)
    (ha : ∀ k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ, ∃ S : (Matrix J J ℂ)ˣ,
      ∀ X, L (atPoint k P.adjoint X) * S.val = S.val * L X)
    (X : Fin r × T → G) (hm : ∀ p, L (X p) = R.axis p)
    (hr : ∀ p, complexificationConjugation g (X p) = X p)
    (ht : ∀ p, X p ∈ P.p) :
    ∃ F : SplitMatrices P r J, F.L = L ∧
      (∀ z, F.H z = ∑ i, (z i : ℂ) • ∑ a, X (i,a)) ∧
      (∀ i, F.axis i = ∑ a, X (i,a)) ∧ (∀ i, F.axis i ≠ 0) := by
  let H := fun z : Fin r → ℝ ↦ ∑ i, (z i:ℂ) • ∑ a, X (i,a)
  have hR (z) : complexificationConjugation g (H z) = H z := by
    simp [H,hr]
  have hT (z) : complexificationLieEquiv P.theta (H z) = -H z := by
    apply (cartan_noncompact_iff_complexTheta_neg _).mp
    exact P.p.sum_mem fun i _ ↦ P.p.smul_mem _ (P.p.sum_mem fun a _ ↦ ht _)
  let F : SplitMatrices P r J := ⟨L,hl,H,hR,hT,SignedSpectrum.resolution R.block,fun z ↦ by
    rw [show L (H z) = ∑ i, (z i:ℂ) • R.block i by simp only [H,map_sum,map_smul,hm,block]]
    exact R.weights z,ha⟩
  have he (i : Fin r) : F.axis i = ∑ a, X (i,a) := by
    change H (Pi.single i 1) = _
    simp [H]
  refine ⟨F,rfl,fun _ ↦ rfl,he,fun i e ↦ R.nonzero i ?_⟩
  rw [he] at e
  simpa [hm,block] using congrArg L e

#print axioms simultaneous
end PairedLines
end ClassicalFPP.OrdinaryGrading
