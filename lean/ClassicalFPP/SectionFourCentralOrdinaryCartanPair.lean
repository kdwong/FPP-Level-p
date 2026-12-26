import ClassicalFPP.SectionFourCentralOrdinaryCommonPair

/-! The actual rational common Cartan under the full compact stabilizer. -/

noncomputable section

open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (μ : Fin n → ℤ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

local notation "T" => centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "B" => ℂ ⊗[ℝ] T
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => centralOriginalCommonAmbientPair s hs μ
local notation "Y" => centralRegularComplexSplit s hs
local notation "Z" => originalNativeParameterElement n (signedContent μ)

/-- The simultaneous centralizer is stable under the rational action of
the full common compact subgroup. -/
def centralOriginalCommonCartanSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g :=
  RationalComodule.jointCentralizer (P).adjoint
    (centralOriginalCommonAdjoint_preservesBracket s hs μ) Y Z
    (centralOriginalCommonAdjoint_fixes_split s hs μ)
    (centralOriginalCommonAdjoint_fixes_grading s hs μ)

/-- In the central normal form, the rational simultaneous centralizer is
exactly the chosen common Cartan. -/
theorem centralOriginalCommonCartanSubcomodule_eq {j b : ℕ}
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    letI := (P).adjoint
    (centralOriginalCommonCartanSubcomodule s hs μ).toSubmodule =
      (centralCommonCartan s hs).toSubmodule := by
  letI := (P).adjoint
  ext X
  change X ∈ centralOriginalCommonCartanSubcomodule s hs μ ↔
    X ∈ centralCommonCartan s hs
  rw [centralOriginalCommonCartanSubcomodule,
    RationalComodule.mem_jointCentralizer]
  exact central_joint_centralizer_iff_commonCartan s hs μ hlen hform X

/-- The paper's common Cartan, with its inherited rational coaction. -/
def centralOriginalCommonCartanRational {j b : ℕ}
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  let N := centralOriginalCommonCartanSubcomodule s hs μ
  have hN := centralOriginalCommonCartanSubcomodule_eq s hs μ hlen hform
  refine TauCeti.Subcomodule.ofSubmodule (centralCommonCartan s hs).toSubmodule ?_
  rw [← hN]
  intro x hx
  exact N.coact_mem hx

/-- Every tangent vector of the common compact stabilizer belongs to
the common Cartan. -/
theorem centralOriginalCommonCompact_inclusion_mem_cartan {j b : ℕ}
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    (P).inclusion D ∈ centralCommonCartan s hs := by
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hcomm (W : g) (hW : (P).adjoint.coact W = W ⊗ₜ[ℂ] (1 : B)) :
      ⁅W, (P).inclusion D⁆ = 0 := by
    have hd := LinearMap.congr_fun
      ((centralOriginalCommonAdjointModule s hs μ).differential D) W
    change ⁅(P).inclusion D, W⁆ =
      LinearMap.tensorComponent (tangentFunctional B D) ((P).adjoint.coact W) at hd
    rw [hW, LinearMap.tensorComponent_tmul, h1, zero_smul] at hd
    calc
      ⁅W, (P).inclusion D⁆ = -⁅(P).inclusion D, W⁆ := (lie_skew _ _).symm
      _ = 0 := by rw [hd, neg_zero]
  exact (central_joint_centralizer_iff_commonCartan s hs μ hlen hform
    ((P).inclusion D)).mp
      ⟨hcomm Y (centralOriginalCommonAdjoint_fixes_split s hs μ),
        hcomm Z (centralOriginalCommonAdjoint_fixes_grading s hs μ)⟩

/-- The actual common Cartan pair, retaining the full compact
stabilizer and all its finite components. -/
def centralOriginalCommonCartanPair {j b : ℕ}
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    PairCoordinates B (centralCommonCartan s hs) where
  inclusion :=
    { toFun D := ⟨(P).inclusion D,
        centralOriginalCommonCompact_inclusion_mem_cartan s hs μ hlen hform D⟩
      map_add' D E := Subtype.ext ((P).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((P).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((P).inclusion.map_lie D E) }
  adjoint :=
    letI := (P).adjoint
    (centralOriginalCommonCartanRational s hs μ hlen hform).instComodule

end ClassicalFPP.SectionFour
