import SharedGK.Modules.Basic
import SharedGK.HermitianForms.SignatureIndices
import SharedGK.LowestTypes.InducingObject

/-! The proper-parabolic correspondence entirely in the shared algebraic categories. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree


set_option autoImplicit false

/-- Theorem 2.3 for a proper parabolic. The inducing object belongs to the
Serre subcategory. The middle-degree functor and the subquotient maps are
in the ambient abelian category. The two uniqueness clauses quantify over
objects of the indicated categories. -/
def Selected (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight) : Prop :=
  ∃ W : HC.{0} J, Simple W ∧
    ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h) (S : GK.{0} H)
      (i : S ⟶ (A).obj W.obj) (q : S ⟶ Y.obj),
      RealizesLowestTypes C Y W μ a ξ lam i q ∧
      HermitianCorrespondence C Y W ∧
      SignatureInclusion C Y W μ ξ (imageInQuotient C W.obj i q) ∧
      (∀ W' : HC.{0} J, Corresponds C Y W' μ a → Nonempty (W ≅ W')) ∧
      ∀ U : GK.{0} H, Simple U → U.IsSubquotient ((A).obj W.obj) →
        U.toJointRepresentation.ContainsType ((R).action δ.action) → Nonempty (Y.obj ≅ U)

set_option maxHeartbeats 600000 in
theorem selected_of_selectedHC (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (h : SelectedHC C Y δ μ a) : Selected C Y δ μ a := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  obtain ⟨T, hs, _, _, herm, sig, ui, us⟩ := h
  let W := realizeLevi C T.inducing T.harishChandra
  let i := selectedInclusion C (X := Y) (Z := T.inducing) T.realization
  let q := selectedQuotient C (X := Y) (Z := T.inducing) T.realization
  have hI : imageInQuotient C W.obj i q =
      selectedImage C (X := Y) (Z := T.inducing) T.realization :=
    imageInQuotient_eq C Y (Z := T.inducing) T.realization
  refine ⟨W, hs, T.lowestWeight, T.parameter, _, i, q,
    ⟨selectedMono C (X := Y) (Z := T.inducing) T.realization,
      selectedEpi C (X := Y) (Z := T.inducing) T.realization, weightIdentities C Y T, ?_⟩,
    (hermitianCorrespondence_iff C Y T).mpr herm, ?_, ?_, us⟩
  · rw [hI]
    exact lowestCorrespondence C Y T
  · rw [hI]
    exact SignatureComparison.inclusion C Y W ((signatureComparison_iff C Y T _).mpr sig)
  · intro W' hw
    obtain ⟨T', ⟨e⟩⟩ := corresponds_has_datum C Y W' hw
    exact (ui T').map (· ≪≫ e)

end ClassicalFPP.ABPTV
