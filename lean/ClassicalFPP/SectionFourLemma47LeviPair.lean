import ClassicalFPP.SectionFourLemma47CompactCoordinate
import ClassicalFPP.RationalFixedLieAction

/-! The Levi algebraic pair of the split parabolic in Lemma 4.7. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (d : Fin n → ℝ)

local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "Q" => lemma47SplitAmbientPair d
local notation "Psp" => originalSymplecticCartanPair n
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)

local instance : Module.Flat ℂ B :=
  @Module.Flat.of_free ℂ B _ _ _ (Module.Free.of_divisionRing ℂ B)

/-- The adjoint representation of the original ambient split pair. -/
abbrev lemma47SplitAdjointModule : PairModule (Q) :=
  PairModule.restrictCompact (lemma47SplitCompactPairRestriction d)
    (PairModule.adjointModule (Psp).algebraicPair (Psp).preservesBracket (Psp).adjoint_differential)

private theorem mem_originalSplitLevi_iff_lie_eq_zero (X : g) :
    X ∈ L ↔ ⁅H, X⁆ = 0 := by
  let e := symplecticComplexification (I := Fin n)
  change e X ∈ lemma47SplitLeviMatrixLie (S := ℂ) d ↔ _
  rw [lemma47SplitLeviMatrixLie_iff_commute]
  have hmat (U V : g) :
      (e ⁅U, V⁆).val = (e U).val * (e V).val - (e V).val * (e U).val := by
    rw [LieEquiv.map_lie]
    rfl
  rw [← lemma47ComplexSplitElement_matrix d]
  constructor
  · intro hX
    apply e.injective
    apply Subtype.ext
    change (e ⁅H, X⁆).val = (e 0).val
    rw [hmat, map_zero]
    exact sub_eq_zero.mpr hX.eq.symm
  · intro hx
    have he := hmat H X
    rw [hx, map_zero] at he
    exact (sub_eq_zero.mp he.symm).symm

/-- The original split Levi is the zero eigenspace of a rational
endomorphism of the adjoint representation. -/
def lemma47SplitLeviSubcomodule :
    letI := (Q).adjoint
    TauCeti.Subcomodule ℂ B g := by
  let _ := (Q).adjoint
  let _ := (lemma47SplitAdjointModule d).coaction
  let N : TauCeti.Subcomodule ℂ B g := OrdinaryInduction.fixedActionEigenspace (lemma47SplitAdjointModule d)
    H (lemma47SplitAmbientPair_adjoint_fixes_split d) 0
  have hN : N.toSubmodule = (L).toSubmodule := by
    ext X
    have he := OrdinaryInduction.mem_fixedActionEigenspace (lemma47SplitAdjointModule d)
      H (lemma47SplitAmbientPair_adjoint_fixes_split d) 0 X
    change X ∈ N ↔ ⁅H, X⁆ = (0 : ℂ) • X at he
    change X ∈ N ↔ X ∈ L
    exact (he.trans (by rw [zero_smul])).trans (mem_originalSplitLevi_iff_lie_eq_zero d X).symm
  refine TauCeti.Subcomodule.ofSubmodule (L).toSubmodule ?_
  rw [← hN]
  exact fun _ hx ↦ N.coact_mem hx

/-- The actual Levi Lie algebra with the full rational compact
stabilizer of the split element. -/
def lemma47SplitLeviPair : AlgebraicPair B L where
  inclusion :=
    { toFun := fun D ↦ ⟨(Q).inclusion D, lemma47SplitAmbientPair_inclusion_mem_levi d D⟩
      map_add' D E := Subtype.ext ((Q).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((Q).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((Q).inclusion.map_lie D E) }
  adjoint :=
    letI := (Q).adjoint
    (lemma47SplitLeviSubcomodule d).instComodule

theorem lemma47SplitLeviPair_inclusion :
    (L).incl.comp (lemma47SplitLeviPair d).inclusion = (Q).inclusion := rfl

theorem lemma47SplitLeviPair_adjoint :
    ((L).incl.toLinearMap.rTensor B).comp (lemma47SplitLeviPair d).adjoint.coact =
      (Q).adjoint.coact.comp (L).incl.toLinearMap :=
  letI := (Q).adjoint
  (lemma47SplitLeviSubcomodule d).subtype.map_coact

end ClassicalFPP.SectionFour
