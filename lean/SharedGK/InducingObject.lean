import SharedGK.ReadSelection
import SharedGK.LeviWeights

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
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "F" => leviIdentity Q C.levi_isLinearlyReductive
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

theorem writeLevi_lowest (W : HC.{0} J) (τ : LeviCompactType B) (ξ : C.Weight) :
    IsLowestLevi C W.obj τ ξ ↔ C.IsLeviLowest (writeLevi C W) τ ξ := by
  have he (σ : LeviCompactType B) := LeviCompactType.occurs_iff_containsType L σ (writeLevi C W)
  simp only [IsLowestLevi, BottomLayerCartan.IsLeviLowest, he, writeLevi_joint]
  all_goals rfl

theorem writeLevi_isotypic (W : HC.{0} J) (τ : LeviCompactType B) :
    isotypic ((L).action τ.action) W.obj.compactAction = τ.isotypic (writeLevi C W).coaction :=
  (congrArg (isotypic ((L).action τ.action)) (writeLevi_compact C W).symm).trans
    (τ.joint_isotypic L (writeLevi C W))

variable {μ a : C.Weight}

set_option maxHeartbeats 450000 in
/-- A realization in the abelian category supplies the original inducing
datum. In particular its uniqueness can be tested among all Levi objects. -/
theorem corresponds_has_datum (Y : HC.{0} H) (W : HC.{0} J) (h : Corresponds C Y W μ a) :
    ∃ T : PresentationDatum C Y μ a, Nonempty (realizeLevi C T.inducing T.harishChandra ≅ W) := by
  obtain ⟨hs, ξ, lam, S, i, q, hi, hq, hw, hl, hr⟩ := h
  obtain ⟨⟨τ, hτ⟩, ha, hμ, hχ, hc⟩ := hw
  let D₀ := readSelection C Y W i q
  let Z : SectionThree.SelectedCohomologicalDatum Q (ambientAction C Y) :=
    ⟨writeLevi C W, lam, writeLevi_hc C W, writeLevi_simple C W hs, hχ,
      D₀.source, D₀.inclusion, D₀.quotient, D₀.injective, D₀.surjective⟩
  refine ⟨⟨Z, D₀, τ, ξ, (writeLevi_lowest C W τ ξ).mp hτ, ha, hμ, hc, ?_, ?_⟩,
    ⟨writeLeviIso C W⟩⟩
  · intro ρ η hρ
    obtain ⟨σ, hwσ, hlσ, hf⟩ := hl ρ η ((writeLevi_lowest C W ρ η).mpr hρ)
    refine ⟨σ, hwσ, (D.lowest_fromJoint R (ambientJoint C Y) (ambientJoint_hc C Y) σ).mp hlσ, ?_⟩
    rw [writeLevi_isotypic C W ρ, ← readSelection_image C Y W i q] at hf
    have hσ : isotypic ((R).action σ.action) Y.obj.compactAction =
        σ.isotypic (ambientAction C Y).compactAction :=
      σ.joint_isotypic R (ambientJoint C Y) (ambientJoint_hc C Y)
    rw [hσ] at hf
    exact hf
  · intro σ η hlσ hwσ
    obtain ⟨ρ, ζ, hρ, e⟩ := hr σ η
      ((D.lowest_fromJoint R (ambientJoint C Y) (ambientJoint_hc C Y) σ).mpr hlσ) hwσ
    exact ⟨ρ, ζ, (writeLevi_lowest C W ρ ζ).mp hρ, e⟩

end ClassicalFPP.ABPTV
