import AlgebraicFPP.RealRootTriple
import Mathlib.Analysis.Real.Sqrt

/-! Normalization of the opposite root vectors of a noncompact imaginary root. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ComplexConjugate
namespace ClassicalFPP.CartanPair

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g
local notation "B" => P.cartanHermitianForm
local notation "adj" => P.compactAdjoint

open Module
variable (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hC : P.StableCartan C)
  (α : C.h.root) {H E F : ℂ ⊗[ℝ] g}
  (he : ∀ T : C.h, ⁅T.val,E⁆ = α.val T • E)
  (hf : ∀ T : C.h, ⁅T.val,F⁆ = -(α.val T) • F)

include hC he in
theorem root_adjoint_opposite :
    (adj E) ∈ rootSpace C.h (-(α.val : C.h → ℂ)) := by
  apply LieModule.weightSpace_le_genWeightSpace
  apply (LieModule.mem_weightSpace _ _).mpr
  intro T
  have hs : α.val (P.adjointCartan C hC T) = conj (α.val T) :=
    P.adjointCartan_root C hC α T
  have h := congrArg (adj) (he (P.adjointCartan C hC T))
  change P.compactAdjoint ⁅adj T.val,E⁆ =
    P.compactAdjoint (α.val (P.adjointCartan C hC T) • E) at h
  rw [P.compactAdjoint_bracket,P.compactAdjoint_involutive,P.compactAdjoint_smul,
    hs,Complex.conj_conj] at h
  change ⁅T.val,adj E⁆ = -(α.val T) • (adj E)
  rw [neg_smul]
  exact neg_eq_iff_eq_neg.mp h

include hC he hf in
/-- For a noncompact root vector $E$ the real conjugate is $b^2 F$
for a positive real $b$. Thus $b^{-1}E+bF$ is real. -/
theorem root_normalization (ht : IsSl2Triple H E F) (hn : E ∈ P.p) :
    ∃ b : ℝ, 0 < b ∧ σ E = (b:ℂ)^2 • F := by
  have hF : F ∈ rootSpace C.h (-(α.val : C.h → ℂ)) := by
    apply LieModule.weightSpace_le_genWeightSpace
    exact (LieModule.mem_weightSpace _ _).mpr hf
  have hE := P.root_adjoint_opposite C hC α he
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one
    (IsKilling.finrank_rootSpace_eq_one (-α.val) (by simpa using C.h.isNonZero_coe_root α))
    (x := ⟨F,hF⟩) (fun h ↦ ht.f_ne_zero (congrArg Subtype.val h)) ⟨_,hE⟩
  have h : adj E = c • F := (congrArg (fun x : rootSpace C.h (-(α.val : C.h → ℂ)) ↦
    (x : 𝔤)) hc).symm
  obtain ⟨a,ha,rfl⟩ := P.triple_adjoint_positive ht h
  refine ⟨Real.sqrt a,Real.sqrt_pos.mpr ha,?_⟩
  rw [← P.adjoint_noncompact E hn,h,← Complex.ofReal_pow,Real.sq_sqrt ha.le]

end ClassicalFPP.CartanPair
