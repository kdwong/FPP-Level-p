import AlgebraicFPP.CompactCartanRoots
import Mathlib.Algebra.Lie.Sl2

/-! Evaluation of a rational highest weight on the positive compact coroots. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.CompactWeightData
open private compactLieInclusion from ClassicalFPP.RationalFirstLevel
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P}

/-- With the compact Cartan defined over the real form, a highest weight
has nonnegative integral value on every positive compact coroot.
No parabolic or highest weight of the ambient pair is required. -/
theorem IsHighestWeight.coroot_nat {τ : CompactType A} {μ : Module.Dual ℂ D.h}
    (hμ : D.IsHighestWeight τ μ) (hD : D.HasKillingNorm)
    (α : D.h.root) (hα : 0 < (α.val D.positiveElement).re) :
    ∃ n : ℕ, μ (D.coroot α) = (n : ℂ) := by
  obtain ⟨x,y,hxy⟩ := D.coroot_bracket α
  have hn : (α.val : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  have hzero : (D.coroot α : P.k) ≠ 0 := by
    intro h
    have hz : D.coroot α = 0 := Subtype.ext h
    simp [hz] at hn
  have ht : IsSl2Triple (D.coroot α : P.k) (x : P.k) (y : P.k) := by
    refine ⟨hzero,hxy,?_,?_⟩
    · rw [D.compact_root_action hD α.val.toLinear x.property,hn]
      simp [two_smul]
    · rw [D.compact_root_action hD (-α.val.toLinear) y.property]
      simp only [LinearMap.neg_apply,hn,neg_smul,two_smul,one_smul]
  let _ := τ.action
  let d := (RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)).comp
    (compactLieInclusion P)
  letI := LieRingModule.compLieHom (Fin τ.dim → ℂ) d
  letI := LieModule.compLieHom (Fin τ.dim → ℂ) d
  obtain ⟨v,hv,hw,hpos⟩ := hμ
  have hx : (x : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement :=
    LieSubmodule.mem_iSup_of_mem α.val.toLinear (LieSubmodule.mem_iSup_of_mem hα x.property)
  have hp : ht.HasPrimitiveVectorWith v (μ (D.coroot α)) := ⟨hv,hw _,hpos ⟨x,hx⟩⟩
  exact hp.exists_nat

end ClassicalFPP.CompactWeightData
