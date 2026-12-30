import SharedGK.Modules.Basic
import AlgebraicFPP.StarProperRow
import AlgebraicFPP.StarShortInterval
import AlgebraicFPP.StarResidualGeometry

/-! The proper interval, including the empty and singleton intervals. -/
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

theorem starProperSeries_of_geometry
    (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (L : Longest (S) d t) (hd : d < n)
    {G : PositiveCartan (ℂ ⊗[ℝ] g)} (hX : Simple X)
    (Λ : G.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hH : ∃ H, HermitianOn (E) X H)
    (hl : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hw : D.IsHighestWeight μ (C.weight m))
    (hc : 2 ≤ d →
      letI := (E)
      let T := C.chamber (Sites.shifted_strict hm hp)
      let Q := T.parabolic hD L hd
      letI := restrictedPresentation Q (K.reductiveLevis hP Q)
      HasResidualCover C L (T.bottom hD L hd hK hP))
    (hp₀ : letI := (E)
      let T := C.chamber (Sites.shifted_strict hm hp)
      let Q := T.parabolic hD L hd
      letI := restrictedPresentation Q (K.reductiveLevis hP Q)
      let U := T.bottom hD L hd hK hP
      let Z := T.selected hD L hd hK hP hX hl hw
      C.UnitChains X μ L (fun i ↦ ((C.foldedBasis U).repr (Z.parameter + Q.rhoU) i).re)) :
    StarProperSeries ha X C μ L hX hl hw := by
  letI := (E)
  let T := C.chamber (Sites.shifted_strict hm hp)
  let Q := T.parabolic hD L hd
  letI := restrictedPresentation Q (K.reductiveLevis hP Q)
  let U := T.bottom hD L hd hK hP
  let I := T.input hD L hd hK hP hX hl hw
  refine starProperSeries_of_selected K hK hP hD L hd hX hl hw ?_
  dsimp only
  intro hcoord _ _
  refine ⟨?_,hp₀⟩
  rcases lt_or_ge d 2 with hs|hs
  · exact starResidualData_short hK hP hD L hd hs hX hl hw
  haveI : Nontrivial (Fin d) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hs)
  exact starResidualData_of_geometry L hX Λ hχ hH I rfl rfl (hc hs) hcoord

end ClassicalFPP.ABPTV
