import AlgebraicFPP.StarSeries
import AlgebraicFPP.StarInterval
import AlgebraicFPP.ReductiveLevis

/-! The residual series and the positive unitary factors at the same
selected parabolic in Section 8. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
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

/-- The residual spectrum is insensitive to the exterior coordinates
and to changes of signs on the retained coordinates. -/
theorem StarResidualData.congr {L : Longest (S) d t} {v w : Fin n → ℝ}
    (h : StarResidualData ha X C μ L v)
    (he : ∀ k, |w (L.index k)| = |v (L.index k)|) : StarResidualData ha X C μ L w := by
  obtain ⟨r,δ,x,e,hδ,hx,hn,hv,hpos⟩ := h
  exact ⟨r,δ,x,e,hδ,hx,hn,fun j ↦ (he (e j)).trans (hv j),hpos⟩

variable [Nontrivial (Fin n)]

/-- The parabolic, compact Levi, chamber, and infinitesimal character
are fixed by the longest interval and the lowest type. To construct
the series it remains to identify the factors of this selected module. -/
theorem starProperSeries_of_selected
    (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (L : Longest (S) d t) (hd : d < n)
    (hX : Simple X) (hl : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hw : D.IsHighestWeight μ (C.weight m))
    (h : letI := (E)
      let T := C.chamber (Sites.shifted_strict hm hp)
      let Q := T.parabolic hD L hd
      letI := restrictedPresentation Q (K.reductiveLevis hP Q)
      let U := T.bottom hD L hd hK hP
      let Z := T.selected hD L hd hK hP hX hl hw
      (∀ k, C.basis.repr Z.lowestWeight (L.index k) = (t : ℂ) / 2) →
      Z.HermiticityPreserved → Z.HasBottomLayerSignatures →
      StarResidualData ha X C μ L (fun i ↦ ((C.fullBasis U).repr Z.parameter i).re) ∧
      C.UnitChains X μ L (fun i ↦ ((C.foldedBasis U).repr (Z.parameter + Q.rhoU) i).re)) :
    StarProperSeries ha X C μ L hX hl hw := by
  letI := (E)
  let T := C.chamber (Sites.shifted_strict hm hp)
  let Q := T.parabolic hD L hd
  let R := restrictedPresentation Q (K.reductiveLevis hP Q)
  letI := R
  let U := T.bottom hD L hd hK hP
  let I := T.input hD L hd hK hP hX hl hw
  let Z := T.selected hD L hd hK hP hX hl hw
  let ψ := U.fineParameter I (ABPTV.theorem23 P)
  obtain ⟨res,ch⟩ := h (T.selected_lowest hD L hd hK hP hX hl hw)
    (T.selected_hermitian hD L hd hK hP hX hl hw)
    (T.selected_signatures hD L hd hK hP hX hl hw)
  refine ⟨_,inferInstance,inferInstance,Q,R,U,T.dominant hD L hd hK hP,
    T.compact_grading_apply hD L hd hK hP,?_,?_⟩
  · exact res.congr fun k ↦ congrArg (fun z : ℂ ↦ |z.re|)
      (T.selected_coordinate hD L hd hK hP hX hl hw k)
  change C.UnitChains X μ L (fun i ↦ ((C.foldedBasis U).repr (Z.parameter + Q.rhoU) i).re) at ch
  have he : Z.parameter + Q.rhoU = ψ := U.selected_parameter_shift I (ABPTV.theorem23 P)
  rw [he] at ch
  exact ch

end ClassicalFPP.ABPTV
