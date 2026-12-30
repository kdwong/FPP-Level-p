import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourOrdinaryInducingForm
import ClassicalFPP.SectionFourOrdinaryModularTrace
import ClassicalFPP.SectionFourOrdinaryPlaneCompactEvaluation

/-! Compact invariance of the inducing form at the original real points. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "plane" => LinearLeviCoordinates.plane (F) (P) (C)

/-- The prescribed plane form is invariant at a real compact point
of the original ordinary Levi. -/
theorem centralOrdinary_realPoint_preserves_planeForm
    (p : O₀ →ₐ[ℝ] ℝ) (q : LinearLeviPlaneIndices (F))
    (k : ℕ) (hk : 0 < k) (v w : planeDiscreteCarrier) :
    let A := atPoint ((complexPoint O₀ p).comp ((C).compact q).toAlgHom)
      (planeDiscreteRationalCompact k hk)
    planeDiscretePairing k (A v) (A w) = planeDiscretePairing k v w := by
  dsimp only
  rw [centralOrdinary_realPoint_planeCompactAction hs hpos η hη hlen hform p q]
  exact planeDiscretePairing_compact_invariant k hk _ v w

/-- The same positive inducing form is invariant under the original
real compact group and skew-invariant under the projected real Lie action. -/
private theorem exists_form_on_restricted_points {Form K L : Type*}
    (p s q : Form → Prop) (e : Form → L → Prop) (c : L → Prop) (f : K → L)
    (h : ∃ b, p b ∧ s b ∧ (∀ k, c k → e b k) ∧ q b)
    (hf : ∀ k, c (f k)) :
    ∃ b, p b ∧ s b ∧ (∀ k, e b (f k)) ∧ q b := by
  obtain ⟨b,hp,hs,he,hq⟩ := h
  exact ⟨b,hp,hs,fun k ↦ he _ (hf k),hq⟩

theorem centralOrdinary_exists_positiveRealInducingForm
    (J : SRV.InductionGeometry (G) O T) (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2) (plane) (C).compact
      (centralOrdinarySubsetSign s hs S)) :
    ∃ B : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ,
      B.IsSymm ∧ (∀ v ≠ 0, 0 < (B v v).re) ∧
      (∀ (p : O₀ →ₐ[ℝ] ℝ) v w,
        B (atPoint (complexPoint O₀ p) Z.coaction v) (atPoint (complexPoint O₀ p) Z.coaction w) =
          B v w) ∧
      ∀ Y : J.outerRealParabolic,
        let X : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
        let U := J.data.outer.parabolicData.projection X
        ∀ v w, B (Z.action U v) w + B v (Z.action U w) = 0 := by
  refine exists_form_on_restricted_points _ _ _ _ _ (complexPoint O₀)
    (centralOrdinary_exists_positiveInducingForm hs hpos η hη hlen hform J Z S R) ?_
  intro p i
  exact centralOrdinary_realPoint_preserves_planeForm hs hpos η hη hlen hform p i 2 (by decide)

/-- A single positive, real-compact-invariant inducing form gives the mixed
parabolic trace identity along the moving-line deformation. -/
theorem centralOrdinary_exists_positiveRealInducingForm_mixed_trace
    (J : SRV.InductionGeometry (G) O T) (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2) (plane) (C).compact
      (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G).splitSpace)
    (hν : ∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin n) ℝ),
      H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) :
    ∃ B : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ,
      B.IsSymm ∧ (∀ v ≠ 0, 0 < (B v v).re) ∧
      (∀ (p : O₀ →ₐ[ℝ] ℝ) v w,
        B (atPoint (complexPoint O₀ p) Z.coaction v) (atPoint (complexPoint O₀ p) Z.coaction w) =
          B v w) ∧
      ∀ (E : Finset (centralOrdinaryLineIndices (n := n) s)) (t : ℝ)
        (Y : J.outerRealParabolic),
        let N := J.data.outer
        let X : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
        let νt := ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
        let D (μ : Module.Dual ℂ (G).splitSpace) (v : Z.V) :=
          Z.action (N.parabolicData.projection X) v +
            (N.halfDensity.differential X + (J.data.outerSplit.character μ).differential X) • v
        ∀ v w, B (D νt v) w + B v (D (-νt) w) =
          (LinearMap.trace ℝ J.outerRealParabolic
            (LieAlgebra.ad ℝ J.outerRealParabolic Y) : ℂ) * B v w := by
  refine (centralOrdinary_exists_positiveRealInducingForm hs hpos η hη hlen hform J Z S R).imp ?_
  intro B h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro E t Y
  exact centralOrdinary_inducingDifferentials_mixed_real_trace
    hs hpos η hη hlen hform J Z ν hν E t Y B (h.2.2.2 Y)

end ClassicalFPP.SectionFour
