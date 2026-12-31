import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNeighborTensor
import ClassicalFPP.SectionSevenRestriction

/-! Nonvanishing of the projected derivative by a single negative compact root. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
open ClassicalFPP.RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

namespace ClassicalFPP.SectionSeven.LeadingTerm
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  [Group K] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) {μ τ : CompactType A}
local notation "G" => ℂ ⊗[ℝ] g
local notation "V" => Fin μ.dim → ℂ
local notation "W" => Fin τ.dim → ℂ


section
variable {E M T : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup T] [Module ℂ T]

def Projected (α : Representation ℂ K E) (U : Representation ℂ K M) (W₁ : Representation ℂ K T)
    (ζ : Dual ℂ E) (φ : Dual ℂ M) : Prop :=
  ∃ z : M ⊗[ℂ] E, TensorProduct.comm ℂ M E z ∈ isotypic W₁ (α.tprod U) ∧
    ζ (coefficient φ z) ≠ 0

variable {α : Representation ℂ K E} {U : Representation ℂ K M} {W₁ : Representation ℂ K T}
    {L : Type} [AddCommGroup L] [Module ℂ L] {S : Representation ℂ K L}
    (C : Restriction α S) (m : U.IntertwiningMap S)

theorem Projected.detect {φ : Dual ℂ M} (h : Projected α U W₁ C.ζ φ)
    (f : Dual ℂ C.F) (hf : ∀ v, φ v = f (C.ev (m v))) :
    ∃ z : isotypic W₁ (α.tprod U), C.ev (C.derivativeMap m z) ≠ 0 := by
  obtain ⟨z,hz,hn⟩ := h
  have hc (v : M ⊗[ℂ] E) :
      f (C.ev (C.derivativeMap m (TensorProduct.comm ℂ M E v))) = C.ζ (coefficient φ v) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [TensorProduct.comm_tmul,C.derivativeMap_evaluation,on_pure,map_smul,hf,
        smul_eq_mul,mul_comm]
      rfl
  refine ⟨⟨_,hz⟩,fun he ↦ hn ?_⟩
  change C.ev (C.derivativeMap m (TensorProduct.comm ℂ M E z)) = 0 at he
  rw [← hc,he,map_zero]

end

def Visible (D : CompactWeightData P) (ν : Dual ℂ D.h) (ζ : Dual ℂ (G)) : Prop :=
  ∀ z : G, z ≠ 0 → (∀ X : D.h, ⁅(X : P.k).val,z⁆ = ν X • z) →
    ∃ Y : positiveRootSubalgebra D.h (-D.positiveElement), ζ ⁅(Y : P.k).val,z⁆ ≠ 0

theorem from_root {ψ ν : Dual ℂ D.h} {φ : Dual ℂ (V)} {ζ : Dual ℂ (G)}
    (hv : Visible D ν ζ)
    (hφ : TopFunctional (P.compactRationalAction μ.action) D.h D.positiveElement ψ φ)
    (hτ : D.IsHighestWeight τ (ψ + ν)) (hn : D.IsNeighbor μ τ) :
    Projected (adjointAt κ P.pairCoordinates) (typeAt κ μ) (typeAt κ τ) ζ φ := by
  obtain ⟨f,hf,c,ht⟩ := neighbor_tensor κ hn
  obtain ⟨w,hw,hwH,hwN⟩ := hτ
  let a := fun X : P.k ↦ LieAlgebra.ad ℂ (G) X.val
  let z := f w
  have hz : z ≠ 0 := fun h ↦ hw (hf (h.trans f.map_zero.symm))
  have h₀ : coefficient φ z ≠ 0 := by
    refine nonzero a hφ hz ?_
    intro X
    exact (c X w).trans ((congrArg f (hwN X)).trans f.map_zero)
  have h₁ (X : D.h) : ⁅(X : P.k).val,coefficient φ z⁆ = ν X • coefficient φ z := by
    refine weight a hφ ?_ X
    intro U
    exact (c U w).trans ((congrArg f (hwH U)).trans (map_smul f _ _))
  obtain ⟨Y,hY⟩ := hv _ h₀ h₁
  refine ⟨_,ht (P.compactRationalAction τ.action Y w),?_⟩
  rw [← c,lower a hφ Y]
  exact hY

#print axioms from_root
end ClassicalFPP.SectionSeven.LeadingTerm
