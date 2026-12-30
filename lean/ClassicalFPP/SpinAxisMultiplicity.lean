import SharedGK.Modules.Basic
import ClassicalFPP.SpinAxisSpan

noncomputable section

open Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) (i₀ : I)

private local instance axisAddCommGroup (ε : ℂ) :
    AddCommGroup (axisSubrepresentation F i₀ ε).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := X) (axisSubrepresentation F i₀ ε).toSubmodule

def axisInclusionIntertwiner (ε : ℂ) : IntertwiningMap
    (axisSubrepresentation F i₀ ε).toRepresentation
    ((fullRepresentation F).comp (residualInclusion i₀)) :=
  ⟨(axisSubrepresentation F i₀ ε).toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩

/-- Restriction to an axis constituent identifies its full residual multiplicity space with its endomorphisms. -/
def axisMultiplicityEquiv
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val)) (ε : ℂ) (hε : ε * ε = 1) :
    IntertwiningMap ((fullRepresentation F).comp (residualInclusion i₀))
        (axisSubrepresentation F i₀ ε).toRepresentation ≃ₗ[ℂ]
      IntertwiningMap (axisSubrepresentation F i₀ ε).toRepresentation
        (axisSubrepresentation F i₀ ε).toRepresentation := by
  let R := (fullRepresentation F).comp (residualInclusion i₀)
  let S := (axisSubrepresentation F i₀ ε).toRepresentation
  let j := axisInclusionIntertwiner F i₀ ε
  let p := axisProjectionIntertwiner F i₀ ε hε
  let P := axisInvolution F i₀
  let hP := axisInvolution_sq F i₀
  refine LinearEquiv.ofLinearMap ((IntertwiningMap.llcomp S R S).flip j)
    ((IntertwiningMap.llcomp R S S).flip p) ?_ ?_
  · apply LinearMap.ext
    intro f
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change f (involutionProjection P hP ε hε v.val) = f v
    exact congrArg f (involutionProjection_coe P hP ε hε v)
  · apply LinearMap.ext
    intro f
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change f (involutionProjection P hP ε hε v).val = f v
    have hε₀ : ε ≠ 0 := by intro h; simp [h] at hε
    have hf := axisSubrepresentation_hom_eq_zero_of_ne F i₀ hF (-ε) ε (by simpa using hε) hε
      (fun h ↦ hε₀ (CharZero.neg_eq_self_iff.mp h)) (f.comp (axisInclusionIntertwiner F i₀ (-ε)))
    have hz : f (involutionProjection P hP (-ε) (by simpa using hε) v).val = 0 :=
      congrArg (fun T : IntertwiningMap (axisSubrepresentation F i₀ (-ε)).toRepresentation S ↦
        T (involutionProjection P hP (-ε) (by simpa using hε) v)) hf
    have h := congrArg f (involutionProjection_add_opposite P hP ε hε v)
    rw [map_add, hz, add_zero] at h
    exact h

theorem axisMultiplicity_finrank [Nontrivial I] [Nontrivial X] [FiniteDimensional ℂ X]
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val)) (ε : ℂ) (hε : ε * ε = 1) :
    Module.finrank ℂ (IntertwiningMap ((fullRepresentation F).comp (residualInclusion i₀))
      (axisSubrepresentation F i₀ ε).toRepresentation) = 1 := by
  rw [(axisMultiplicityEquiv F i₀ hF ε hε).finrank_eq]
  exact axisSubrepresentation_end_finrank F i₀ hF ε hε

/-- Each residual constituent occurs once in full compact coinduction. -/
theorem axisCompactMultiplicity_finrank [Nontrivial I] [Nontrivial X] [FiniteDimensional ℂ X]
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val)) (ε : ℂ) (hε : ε * ε = 1) :
    Module.finrank ℂ (IntertwiningMap (fullRepresentation F)
      (coind (residualInclusion i₀) (axisSubrepresentation F i₀ ε).toRepresentation)) = 1 := by
  rw [(coinducedIntertwiningEquiv (residualInclusion i₀) (fullRepresentation F)
    (axisSubrepresentation F i₀ ε).toRepresentation).finrank_eq]
  exact axisMultiplicity_finrank F i₀ hF ε hε

theorem odd_axisCompactMultiplicity_finrank [Nontrivial I] (ho : Odd (Fintype.card I))
    (i₀ : I) (ε : ℂ) (hε : ε * ε = 1) :
    Module.finrank ℂ (IntertwiningMap (fullRepresentation (oddCliffordAction ho))
      (coind (residualInclusion i₀) (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation)) = 1 := by
  let : Module.Finite ℂ (standardSpace I) :=
    Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card I / 2))).ExteriorAlgebra
  exact axisCompactMultiplicity_finrank (oddCliffordAction ho) i₀
    (oddCliffordAction_even_surjective ho) ε hε

theorem odd_axisEndSectionMap_ne_zero [Nontrivial I] (ho : Odd (Fintype.card I))
    (i₀ : I) (ε : ℂ) (hε : ε * ε = 1) {x : ℂ} (hx : x ≠ 0) :
    fullEndSectionMap (oddCliffordAction ho) i₀
      (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation
      (axisProjectionIntertwiner (oddCliffordAction ho) i₀ ε hε) x ≠ 0 :=
  fullEndSectionMap_ne_zero (oddCliffordAction ho) i₀ _ _
    (axisProjectionIntertwiner_ne_zero (oddCliffordAction ho) i₀ ε hε) hx

end ClassicalFPP.SpinClifford
