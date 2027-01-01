import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalParabolic
import AlgebraicFPP.PlaneInnerOrder

/-! The action of the terminal reflection on the parabolic and its Levi quotient. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
    {M : GKCoordinates B V} [pM : M.Presentation]
    {a d : Grade r} {N : NormalizedData P.pairCoordinates M}
    (R : IsFlag P u (F.H a.val) N)

local notation "q" => N.parabolicData.parabolic
local notation "π" => N.parabolicData.projection
variable (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)) (he : e (F.H a.val) = F.H d.val)

include R he in
theorem image_parabolic (h : nonnegativeAdjointSubalgebra (F.H d.val) =
    nonnegativeAdjointSubalgebra (F.H a.val)) :
    (q).map e.toLieHom = q := by
  rw [R.parabolic,map_nonnegativeAdjoint_eq,he,h]

include R he in
theorem transports_projection (x y : q) (hy : y.val = e x.val) :
    (π y).val = e (π x).val := by
  have hz (t : q) : ⁅F.H a.val,(π t).val⁆ = 0 :=
    (congrArg (fun U : LieSubalgebra ℂ (G) ↦ (π t).val ∈ U) R.centralizer).mp (π t).property
  have hd : ⁅F.H d.val,e (π x).val⁆ = 0 := by
    rw [←he,←e.map_lie,hz,map_zero]
  have hx : y.val - e (π x).val ∈ positiveAdjointSpace (F.H d.val) := by
    rw [hy,←map_sub,←he,←map_positiveAdjointSpace]
    exact Submodule.mem_map.mpr ⟨_,R.difference x,rfl⟩
  apply F.faithful
  apply F.R.ext_block
  intro i j
  by_cases hij : i = j
  · subst j
    have hx' := (F.axes d.val).positive_entry hx (i := i) (j := i) le_rfl
    have hy' := (F.axes a.val).positive_entry (R.difference y) (i := i) (j := i) le_rfl
    rw [map_sub,map_sub,sub_eq_zero] at hx' hy'
    exact hy'.symm.trans hx'
  exact (((F.axes a.val).centralizes_iff F.faithful (grade_injective a) _).mp (hz y) i j hij).trans
    (((F.axes d.val).centralizes_iff F.faithful (grade_injective d) _).mp hd i j hij).symm

include R he in
theorem reflected_parabolic (h : nonnegativeAdjointSubalgebra (F.H d.val) =
    nonnegativeAdjointSubalgebra (F.H a.val)) :
    ∃ j : (q) ≃ₗ⁅ℂ⁆ (q), (∀ x, e x.val = (j x).val) ∧
      (∀ x, (π (j x)).val = e (π x).val) ∧ (∀ x, π (j x) = 0 ↔ π x = 0) := by
  let j := e.ofSubalgebras (q) (q) (F.image_parabolic R e he h)
  have hj (x : q) : (j x).val = e x.val := LieEquiv.ofSubalgebras_apply _ _ _ _ _
  have hp (x : q) := F.transports_projection R e he x (j x) (hj x)
  refine ⟨j,fun x ↦ (hj x).symm,hp,fun x ↦ ⟨fun hz ↦ ?_,fun hz ↦ ?_⟩⟩
  · apply Subtype.ext
    apply e.injective
    change e (π x).val = e 0
    rw [← hp,hz]
    exact (map_zero e).symm
  apply Subtype.ext
  rw [hp,hz]
  exact map_zero e

#print axioms reflected_parabolic
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
