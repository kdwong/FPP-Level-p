import SharedGK.Modules.Basic
import SharedGK.LowestTypes.ReadSelection
import SharedGK.LowestTypes.LeviWeights

/-! A criterion for the corresponding inducing object in the Harish-Chandra category. -/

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
local notation "R₀" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L₀" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

set_option autoImplicit false

/-- A realization with the prescribed parameters, both directions of
lowest-type transfer and the specified image in the quotient. -/
def RealizesLowestTypes (Y : HC.{0} H) (W : HC.{0} J) (μ a ξ : C.Weight)
    (lam : Module.Dual ℂ Q.C.h) {S : GK.{0} H} (i : S ⟶ (A).obj W.obj) (q : S ⟶ Y.obj) : Prop :=
  Mono i ∧ Epi q ∧ WeightIdentities C Y W μ a ξ lam ∧
    LowestCorrespondence C Y W (imageInQuotient C W.obj i q)

/-- The inducing object is simple and occurs with the specified weight,
character and lowest-type data in a subquotient presentation. -/
def Corresponds (Y : HC.{0} H) (W : HC.{0} J) (μ a : C.Weight) : Prop :=
  Simple W ∧ ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h)
    (S : GK.{0} H) (i : S ⟶ (A).obj W.obj) (q : S ⟶ Y.obj),
    RealizesLowestTypes C Y W μ a ξ lam i q

variable {μ a : C.Weight}

set_option maxHeartbeats 450000 in
/-- A realization in the abelian category supplies the original inducing
datum. In particular its uniqueness can be tested among all Levi objects. -/
theorem corresponds_has_datum (Y : HC.{0} H) (W : HC.{0} J) (h : Corresponds C Y W μ a) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    ∃ T : PresentationDatum C Y μ a, Nonempty (realizeLevi C T.inducing T.harishChandra ≅ W) := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  obtain ⟨hs, ξ, lam, S, i, q, hi, hq, hw, hl, hr⟩ := h
  obtain ⟨⟨τ, hτ⟩, ha, hμ, hχ, hc⟩ := hw
  let D₀ := readSelection C Y W i q
  let Z : SelectedCohomologicalDatum Q Y :=
    ⟨W.obj, lam, W.obj.isHC_iff.mp W.property, (Representations.simple_iff (P := Q.leviPair) W.obj).mpr
      ((GK.simple_iff _).mp ((HC.simple_iff _).mp hs)), hχ,
      D₀.source, D₀.inclusion, D₀.quotient, D₀.injective, D₀.surjective⟩
  refine ⟨⟨Z, D₀, τ, ξ, (lowestLevi_iff C W.obj τ ξ).mp hτ, ha, hμ, hc, ?_, ?_⟩,
    ⟨Iso.refl W⟩⟩
  · intro ρ η hρ
    obtain ⟨σ, hwσ, hlσ, hf⟩ := hl ρ η ((lowestLevi_iff C W.obj ρ η).mpr hρ)
    refine ⟨σ, hwσ, (D.lowest_joint_iff (inCoordinates (P := P.pairCoordinates) (R₀) Y) σ).mp hlσ, ?_⟩
    erw [ρ.joint_isotypic (P := Q.leviPair) (L := (L₀)) W.obj, ← readSelection_image C Y W i q] at hf
    have hσ : isotypic ((R₀).action σ.action) Y.obj.compactAction =
        σ.isotypic (inCoordinates (P := P.pairCoordinates) (R₀) Y).coaction :=
      σ.joint_isotypic (P := P) (R := (R₀)) Y
    erw [hσ] at hf
    exact hf
  · intro σ η hlσ hwσ
    obtain ⟨ρ, ζ, hρ, e⟩ := hr σ η
      ((D.lowest_joint_iff (inCoordinates (P := P.pairCoordinates) (R₀) Y) σ).mpr hlσ) hwσ
    exact ⟨ρ, ζ, (lowestLevi_iff C W.obj ρ ζ).mp hρ, e⟩

end ClassicalFPP.ABPTV
