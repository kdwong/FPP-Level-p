import ClassicalFPP.SectionFourOrdinaryFlagBlockDeterminant
import ClassicalFPP.SectionFourOrdinaryFlagComparison
import ClassicalFPP.SectionFourCentralCommonRootWords

/-! The graded quotients of the chosen real flag are indexed by the
actual inducing blocks, even when the continuous parameter has ties. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "cartan" => centralCommonCartan s hs
local notation "coord" => centralCommonCartanCoordinates s hs
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- Equality of two signed grades of the chosen flag is precisely
membership in the same signed split-axis block. -/
theorem centralOrdinaryGrading_signed_eq_iff
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (i k : Fin n ⊕ Fin n) :
    w x.val i = w x.val k ↔ centralRegularSplitSameBlock s hs i k := by
  rw [← centralRegularSplitWeights_eq_iff_sameBlock]
  by_cases hik : i = k
  · simp [hik]
  let v := integerSymplecticRoot i k
  have hv : v ∈ integerSymplecticRootSet n :=
    Finset.mem_image.mpr ⟨(i, k),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hik⟩, rfl⟩
  obtain ⟨β, hβ⟩ := centralCommon_exists_root_of_integerWord s hs v hv
  have hvalue (H : (cartan)) (d : centralSplitFunctions s hs)
      (hH : H.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) :
      β.1 H = (w d.val i : ℂ) - (w d.val k : ℂ) := by
    have hc : (coord) H = fun p ↦ (d.val p : ℂ) := by
      funext p
      rw [centralCommonCartanCoordinates_apply, hH, centralCommonCoordinates_realSplit,
        Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    rw [hβ, integerCoordinateFunctional_root, hc]
    cases i <;> cases k <;> simp [nativeSignedDiagonal, OrdinaryInduction.splitDiagonalWeights]
  have hzero (H : (cartan)) (d : centralSplitFunctions s hs)
      (hH : H.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) :
      β.1 H = 0 ↔ w d.val i = w d.val k := by
    rw [hvalue H d hH, sub_eq_zero, Complex.ofReal_inj]
  obtain ⟨Y, hY, hY₀⟩ := β.1.exists_ne_zero
  have hcentral (H : (cartan)) :
      β.1 H = 0 ↔ Y ∈ OrdinaryInduction.SRV.elementCentralizer H.val := by
    change β.1 H = 0 ↔ ⁅H.val, Y⁆ = 0
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace hY H
    change ⁅H.val, Y⁆ = β.1 H • Y at he
    rw [he, smul_eq_zero]
    simp only [hY₀, or_false]
  let H := (G).splitGrading
  let d := centralRegularSplitFunction s hs
  have hH : H.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d := rfl
  change w x.val i = w x.val k ↔ w d.val i = w d.val k
  rw [← hzero J.ordinaryGrading x hx, ← hzero H d hH,
    hcentral J.ordinaryGrading, hcentral H, J.ordinaryGrading_levi]
  rfl

/-- The graded quotient labelled by a prescribed ordinary Levi factor
has exactly the indices of the corresponding positive split-axis fiber. -/
def centralOrdinaryFlagGradeEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (q : Fin (n - s)) :
    {i : Fin n // centralSplitAxis s hs i = q} ≃
      OrdinaryFlagGrade x.val (x.val (centralSplitAxisRepresentative s q)) := by
  let p := centralSplitAxisRepresentative s q
  have hp : centralSplitAxis s hs p = q :=
    (centralSplitAxis_eq_iff s hs q p).mpr (Or.inl rfl)
  let h (i : Fin n ⊕ Fin n) :=
    centralOrdinaryGrading_signed_eq_iff hs hpos mu hmu hlen hform J x hx i (.inl p)
  let f (i : {i : Fin n // centralSplitAxis s hs i = q}) :
      OrdinaryFlagGrade x.val (x.val p) :=
    ⟨.inl i.val, (h (.inl i.val)).mpr (i.property.trans hp.symm)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i k hik
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val hik))
  · intro z
    have hz := (h z.val).mp z.property
    obtain ⟨i | i, hi⟩ := z
    · have hiq : centralSplitAxis s hs i = q := (show centralSplitAxis s hs i = centralSplitAxis s hs p from hz).trans hp
      exact ⟨⟨i, hiq⟩, Subtype.ext rfl⟩
    · exact False.elim hz

end ClassicalFPP.SectionFour
