import SharedGK.AmbientObject

/-! Lowest weights, isotypic embeddings and the infinitesimal character of the inducing object. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 600000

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


/-- Minimal shifted norm among highest weights of types of the full Levi group. -/
def IsLowestLevi (W : GK.{0} J) (τ : LeviCompactType B) (ξ : C.Weight) : Prop :=
  W.toJointRepresentation.ContainsType ((L).action τ.action) ∧ C.IsLeviHighestWeight τ ξ ∧
    ∀ (σ : LeviCompactType B) η,
      W.toJointRepresentation.ContainsType ((L).action σ.action) → C.IsLeviHighestWeight σ η →
      D.weightForm (ξ + 2 • C.leviRhoCompact) (ξ + 2 • C.leviRhoCompact) ≤
        D.weightForm (η + 2 • C.leviRhoCompact) (η + 2 • C.leviRhoCompact)

theorem lowestLevi_iff (Z : GKModule.{0} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight) :
    IsLowestLevi C ((F).functor.obj Z) τ ξ ↔ C.IsLeviLowest Z τ ξ := by
  have he (σ : LeviCompactType B) := LeviCompactType.occurs_iff_containsType L σ Z
  simp only [IsLowestLevi, levi_joint, BottomLayerCartan.IsLeviLowest, he]
  rfl

/-- The Levi character is evaluated on the Lie action of the given object.
The choice of coaction in the presentation does not enter this condition. -/
abbrev HasLeviParameter (W : GK.{0} J) (lam : Module.Dual ℂ Q.C.h) : Prop :=
  let χ : Q.C.h →ₗ⁅ℂ⁆ ℂ :=
    { (lam + Q.rhoL) with
      map_lie' := by
        intro X Y
        change (lam + Q.rhoL) ⁅X, Y⁆ = ⁅(lam + Q.rhoL) X, (lam + Q.rhoL) Y⁆
        rw [LieModule.IsTrivial.trivial, map_zero]
        exact (sub_eq_zero.mpr (mul_comm _ _)).symm }
  let U := UniversalEnvelopingAlgebra ℂ Q.l
  let i : UniversalEnvelopingAlgebra ℂ Q.C.h →ₐ[ℂ] U :=
    UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp (LieSubalgebra.inclusion Q.cartan_le_levi))
  let nPlus := (positiveRootSubalgebra Q.C.h Q.C.positiveElement).comap Q.l.incl
  ∃ p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ Q.C.h,
    (∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ Submodule.span ℂ
      {t : U | ∃ (Y : nPlus) (v : U), t = UniversalEnvelopingAlgebra.ι ℂ (Y : Q.l) * v}) ∧
    HasInfinitesimalCharacter W.lieAction ((UniversalEnvelopingAlgebra.lift ℂ χ).comp p)


/-- The shift of infinitesimal character and the two identities on the chosen
lowest weights for the compact Cartan. -/
def WeightIdentities (Y : HC.{0} H) (W : HC.{0} J) (μ a ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h) : Prop :=
  (∃ τ : LeviCompactType B, IsLowestLevi C W.obj τ ξ) ∧
  C.IsLeviLambdaA ξ (a - Q.rhoU.comp C.includeCompact) ∧
  μ = ξ + C.noncompactShift ∧ HasLeviParameter C W.obj lam ∧
  HasInfinitesimalCharacter Y.obj.lieAction (Q.C.centralCharacter (lam + Q.rhoU))

/-- Every lowest Levi type gives a lowest ambient type by translation, with
a linear injection on the whole isotypic subspace. Every ambient lowest
weight arises from a lowest Levi type by this same translation. -/
def LowestCorrespondence (Y : HC.{0} H) (W : HC.{0} J) (image : Submodule ℂ Y.obj.V) : Prop :=
  (∀ τ ξ, IsLowestLevi C W.obj τ ξ →
    ∃ σ : CompactType A₀, D.IsHighestWeight σ (ξ + C.noncompactShift) ∧
      D.IsLowestJoint R Y.obj.toJointRepresentation σ ∧
      ∃ f : isotypic ((L).action τ.action) W.obj.compactAction →ₗ[ℂ]
        isotypic ((R).action σ.action) Y.obj.compactAction,
        Function.Injective f ∧ ∀ v, (f v : Y.obj.V) ∈ image) ∧
  ∀ σ η, D.IsLowestJoint R Y.obj.toJointRepresentation σ → D.IsHighestWeight σ η →
    ∃ τ ξ, IsLowestLevi C W.obj τ ξ ∧ η = ξ + C.noncompactShift

variable {μ a : C.Weight}

theorem weightIdentities (Y : HC.{0} H) (T : PresentationDatum C Y μ a) :
    WeightIdentities C Y (realizeLevi C T.inducing T.harishChandra) μ a T.lowestWeight T.parameter :=
  ⟨⟨T.lowestType, (lowestLevi_iff C T.inducing _ _).mpr T.lowest⟩,
    T.levi_lambda, T.weight_shift, T.character, T.character_shift⟩

set_option maxHeartbeats 600000 in
theorem lowestCorrespondence (Y : HC.{0} H) (T : PresentationDatum C Y μ a) :
    LowestCorrespondence C Y (realizeLevi C T.inducing T.harishChandra) (selectedImage C T.realization) := by
  rw [selectedImage_eq]
  constructor
  · intro τ ξ hτ
    obtain ⟨σ, hw, hl, he⟩ := T.lowest_correspondence τ ξ
      ((lowestLevi_iff C T.inducing τ ξ).mp hτ)
    refine ⟨σ, hw, (D.lowest_fromJoint R (ambientJoint C Y) (ambientJoint_hc C Y) σ).mpr hl, ?_⟩
    change ∃ f : isotypic ((L).action τ.action) (T.inducing.joint L).compactAction →ₗ[ℂ]
      isotypic ((R).action σ.action) Y.obj.toJointRepresentation.compactAction,
      Function.Injective f ∧ ∀ v, (f v : Y.obj.V) ∈
        T.realization.bottomLayerImage C.ambientPoints C.leviPoints
    rw [τ.joint_isotypic L T.inducing, σ.joint_isotypic R (ambientJoint C Y) (ambientJoint_hc C Y)]
    exact he
  · intro σ η hl hw
    obtain ⟨τ, ξ, hτ, e⟩ := T.lowest_inverse σ η ((D.lowest_fromJoint R (ambientJoint C Y) (ambientJoint_hc C Y) σ).mp hl) hw
    exact ⟨τ, ξ, (lowestLevi_iff C T.inducing _ _).mpr hτ, e⟩

end ClassicalFPP.ABPTV
