import AlgebraicFPP.StarProperRow
import ClassicalFPP.SectionEightCentralDirection

/-! Empty and one-dimensional residual factors in the selected parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n d : ℕ} {t : ℤ}
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {X : HC.{0} (ambient P ha)}
  {C : StarCoordinates D n} {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp

variable [Nontrivial (Fin n)]

/-- For a retained interval of length at most one, the residual
coordinate of the selected parameter vanishes. -/
theorem starResidualData_short
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (L : Longest (S) d t) (hd : d < n) (hs : d < 2)
    (hX : Simple X) (hl : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hw : D.IsHighestWeight μ (C.weight m))
    [R : ((C.chamber (Sites.shifted_strict hm hp)).parabolic hD L hd).ambientPair.Presentation] :
    letI := (E)
    let T := C.chamber (Sites.shifted_strict hm hp)
    let U := T.bottom hD L hd hK hP
    let Z := T.selected hD L hd hK hP hX hl hw
    StarResidualData ha X C μ L (fun i ↦ ((C.fullBasis U).repr Z.parameter i).re) := by
  letI := (E)
  let T := C.chamber (Sites.shifted_strict hm hp)
  let U := T.bottom hD L hd hK hP
  let Z := T.selected hD L hd hK hP hX hl hw
  apply (starResidualData_short_iff ha μ L _ hs).mpr
  intro i
  have hg (j) : (C.coords U.compactGrading j).re = contract d ((S).signedContent j) :=
    (T.compact_grading_apply hD L hd hK hP j).trans (L.grading_apply j).symm
  have hk (j) : contract d ((S).signedContent j) = 0 ↔ j = L.index i := by
    rw [L.contracted_iff]
    constructor
    · rintro ⟨k,rfl⟩
      exact congrArg L.index (Fin.ext (by omega))
    rintro rfl
    exact ⟨i,rfl⟩
  have he := C.parameter_isolated_zero U Z.character Z.lowest.2.1 Z.lowest.1 hg (L.index i) hk
  have hu := T.selected_lowest hD L hd hK hP hX hl hw i
  change ((C.fullBasis U).repr Z.parameter (L.index i)).re = 0
  rw [he,hu,L.short hs,Int.cast_zero,zero_div,Complex.zero_re]

end ClassicalFPP.ABPTV
