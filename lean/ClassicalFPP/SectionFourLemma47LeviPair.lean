import ClassicalFPP.RationalFixedAdjointEigenspace
import SharedGK.Modules.Subpairs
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

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "Q" => lemma47SplitAmbientPair d
local notation "Psp" => originalSymplecticCartanPair n
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)

local instance : Module.Flat ℂ B :=
  @Module.Flat.of_free ℂ B _ _ _ (Module.Free.of_divisionRing ℂ B)

/-- The adjoint representation of the original ambient split pair. -/
abbrev lemma47SplitAdjointModule : Representations (Q) :=
  Representations.restrictCompact (lemma47SplitCompactPairRestriction d)
    (Representations.adjointModule (Psp).pairCoordinates (Psp).preservesBracket (Psp).adjoint_differential)

theorem lemma47SplitAdjoint_bracket : EnvelopingCoaction.PreservesBracket (Q).adjoint :=
  ABPTV.compactRestriction_bracket (P := Psp) (lemma47SplitCompactPairRestriction d)

theorem lemma47SplitAmbient_differential (D : AlgebraicGroupLieAlgebra ℂ B) (X : g) :
    LinearMap.tensorComponent (tangentFunctional B D) ((Q).adjoint.coact X) =
      ⁅(Q).inclusion D, X⁆ :=
  ABPTV.compactRestriction_differential (P := Psp) (lemma47SplitCompactPairRestriction d) D X

/-- The rational adjoint eigenspaces of the split element. -/
def lemma47SplitAdjointEigenspace (z : ℂ) :
    letI := (Q).adjoint
    TauCeti.Subcomodule ℂ B g :=
  RationalComodule.fixedAdjointEigenspace (Q).adjoint (lemma47SplitAdjoint_bracket d)
    H (lemma47SplitAmbientPair_adjoint_fixes_split d) z

theorem lemma47SplitAdjointEigenspace_mem (z : ℂ) (X : g) :
    letI := (Q).adjoint
    X ∈ lemma47SplitAdjointEigenspace d z ↔ ⁅H, X⁆ = z • X := by
  letI := (Q).adjoint
  change X ∈ (lemma47SplitAdjointEigenspace d z).toSubmodule ↔ _
  unfold lemma47SplitAdjointEigenspace
  rw [RationalComodule.fixedAdjointEigenspace_toSubmodule, Module.End.mem_eigenspace_iff] <;> rfl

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
  letI := (Q).adjoint
  let N := lemma47SplitAdjointEigenspace d 0
  have hN : N.toSubmodule = (L).toSubmodule := by
    ext X
    change X ∈ lemma47SplitAdjointEigenspace d 0 ↔ X ∈ L
    rw [lemma47SplitAdjointEigenspace_mem, zero_smul, mem_originalSplitLevi_iff_lie_eq_zero]
  refine TauCeti.Subcomodule.ofSubmodule (L).toSubmodule ?_
  rw [← hN]
  exact fun _ hx ↦ N.coact_mem hx

/-- The actual Levi Lie algebra with the full rational compact
stabilizer of the split element. -/
def lemma47SplitLeviPair : GKCoordinates B L where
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

instance (priority := 100) lemma47SplitLeviPresentation :
    (lemma47SplitLeviPair d).Presentation :=
  (lemma47SplitAmbientPresentation d).subalgebra
    (lemma47SplitLeviPair d) (lemma47SplitLeviPair_inclusion d)
    (lemma47SplitLeviPair_adjoint d)

end ClassicalFPP.SectionFour
