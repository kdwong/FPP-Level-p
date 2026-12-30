import AlgebraicFPP.StarContentSymmetry
import AlgebraicFPP.SelectedRealParameter
import AlgebraicFPP.Symplectic.NestedAtGrading
import ClassicalFPP.SectionEightUnitaryPacketChains
import ClassicalFPP.SectionEightUnitaryParabolic
import ClassicalFPP.SectionEightFoldedParameter

/-! The fine and the unitary inductions in the common Cartan of the interval. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionSix ABPTV RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {n d : ℕ} {t : ℤ} [Nontrivial (Fin n)] {C : StarCoordinates D n}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "S" => Sites.ofWeight m hm hp
variable (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted) (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (hd : d < n)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)
local notation "Qᵢ" => T.parabolic hD L hd
local notation "Uᵢ" => T.bottom hD L hd hK hP
variable [(T.parabolic hD L hd).ambientPair.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A} (hX : Simple X)
  (hl : D.IsLowestJoint R X.obj.toJointRepresentation μ)
  (hw : D.IsHighestWeight μ (C.weight m))

local notation "Iᵢ" => T.input hD L hd hK hP hX hl hw
local notation "Zᵢ" => T.selected hD L hd hK hP hX hl hw


/-- The positive grades give actual unitary chains of the parameter
of the interval. The fine and the unitary parabolics are nested.
No nesting between the unitary and interval parabolics is required. -/
theorem selected_unit_chains
    (K : CompactRealization A) (sel : C.UnitaryPacketSelection)
    {G : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : G.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hH : ∃ H, HermitianOn R X H) :
    C.UnitChains X μ L (fun i ↦
      ((C.foldedBasis (Uᵢ)).repr ((Zᵢ).parameter + (Qᵢ).rhoU) i).re) := by
  obtain ⟨b,hb,hn,hc,hg⟩ := T.signed_weight hD L hd hK hP
  let Q' := (Uᵢ).projectedParameterParabolic b hb hn
  let U := (Uᵢ).atWeight b hb hn
  let I := (Uᵢ).onGrading b hb hn (Iᵢ) hc
  let Y := U.selectedAtFineParameter I (ABPTV.theorem23 P)
  have hq : Q'.grading = T.element (S).signedContent := by
    rw [← U.grading_eq,show U.compactGrading = C.diagonalElement (S).signedContent from hg]
    rfl
  obtain ⟨c,hdc,hnc,hc',N,he,hr⟩ :=
    U.selected_at_grading I Y (ABPTV.theorem23 P) (T.element (S).unitaryGrade)
      (T.imaginary hD _) (T.real_root _)
      (by rw [hq]; exact T.unitary_nonnegative) (T.unitary_proper L hd)
  let Q := U.projectedParameterParabolic c hdc hnc
  let V := U.atWeight c hdc hnc
  let J := U.onGrading c hdc hnc I hc'
  let Z := V.selectedAtFineParameter J (ABPTV.theorem23 P)
  have hv : V.compactGrading = C.diagonalElement (S).unitaryGrade :=
    T.embed.injective he
  let ψ := (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P)
  have hY : Y.parameter + Q'.rhoU = ψ :=
    (U.selected_parameter_shift I (ABPTV.theorem23 P)).trans
      ((Uᵢ).fineParameter_onGrading (Iᵢ) (ABPTV.theorem23 P) b hb hn hc)
  have hZ : Z.parameter + Q.rhoU = ψ :=
    (V.selected_parameter_shift J (ABPTV.theorem23 P)).trans
      ((U.fineParameter_onGrading I (ABPTV.theorem23 P) c hdc hnc hc').trans
        ((Uᵢ).fineParameter_onGrading (Iᵢ) (ABPTV.theorem23 P) b hb hn hc))
  let ν := Z.parameter.comp V.includeCompact
  have eq : ν + Q.rhoU.comp V.includeCompact = ψ.comp (Uᵢ).includeCompact :=
    congrArg (fun p ↦ p.comp V.includeCompact) hZ
  refine C.unit_chains_of_packet hD V hv J U N K hK sel L (sites_order (hm := hm) (hp := hp))
    rfl rfl hH hg Y.inducing Y.parameter (SectionFour.correspondingLeviDatum_mem_packet Y)
    Y.character (Y.parameter_real hX Λ hχ) hr ν ?_ ?_ ?_
  · rw [eq,hY]
    rfl
  · rw [eq]
    exact T.content_symmetry hD L hd hK hP hX hl hw
  intro i
  dsimp only
  rw [eq,show (Zᵢ).parameter + (Qᵢ).rhoU = ψ from
    (Uᵢ).selected_parameter_shift (Iᵢ) (ABPTV.theorem23 P)]
  exact C.folded_parameter (Uᵢ) ψ (T.compact_grading hD L hd hK hP) i

end ClassicalFPP.SectionEight.DiagonalChamber
