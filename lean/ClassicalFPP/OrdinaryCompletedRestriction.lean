import ClassicalFPP.BernsteinCommonHom
import ClassicalFPP.BernsteinAdjunction
import ClassicalFPP.RegularCompletionRestriction

noncomputable section
open CategoryTheory ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.PairHecke
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (Y : Representations.{u} P)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "OrdY" => restrictCompact r Y
local notation "CompY" => completedRestriction D hD hDfin S hS hSfin r hP hQ Y
local notation "reg" => BalancedTensor.regularMap (action D hD hDfin hP Y)
local notation "incl" => completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ Y
local notation "A₀" => completedHomAction D hD hDfin S hS hSfin r hP hQ Y
local notation "unit₀" => fun t : Finset κ ↦
  tensorQuotient S hS hSfin Q hQ (1 ⊗ₜ[ℂ] CompactHecke.localUnit S hS t)

attribute [local irreducible] action completedHomAction

/-- The regular map intertwines ordinary restriction with the completed action. -/
theorem regularMap_restrictionAction (k : ℋ₀) (y : Y.V) :
    (A₀) k ((reg) y) = (reg) (action S hS hSfin hQ (OrdY) k y) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  exact (completedHomAction_apply D hD hDfin S hS hSfin r hP hQ Y k ((reg) y) h).trans
    (restrictionRightLinear_acts D hD hDfin S hS hSfin r hP hQ Y k h y)

/-- Every ordinary restricted vector is locally unital in the regular completion. -/
theorem regularMap_mem_completedRestriction (y : Y.V) :
    (reg) y ∈ BalancedTensor.localVectors (A₀) (unit₀) := by
  have e := exists_localUnit_pairAction S hS hSfin hQ (OrdY) y
  refine ⟨e.choose, fun t ht ↦ ?_⟩
  exact (regularMap_restrictionAction D hD hDfin S hS hSfin r hP hQ Y (unit₀ t) y).trans
    (congrArg (reg) (e.choose_spec t ht))

private def ordinaryRestrictionToCompletedLinear : (OrdY).V →ₗ[ℂ] (CompY).V :=
  (reg).codRestrict (BalancedTensor.localVectors (A₀) (unit₀))
    (regularMap_mem_completedRestriction D hD hDfin S hS hSfin r hP hQ Y)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The natural map from ordinary restriction to completed restriction. -/
def ordinaryRestrictionToCompleted : (OrdY) ⟶ (CompY) := by
  let f := ordinaryRestrictionToCompletedLinear D hD hDfin S hS hSfin r hP hQ Y
  refine Representations.ofMap f ((action_intertwines_iff S hS hSfin hQ f).mp ?_)
  intro k y
  apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ Y
  exact (regularMap_restrictionAction D hD hDfin S hS hSfin r hP hQ Y k y).symm.trans
    (completedRestrictionInclusion_hecke D hD hDfin S hS hSfin r hP hQ Y k (f y)).symm

theorem ordinaryRestrictionToCompleted_inclusion (y : Y.V) :
    (incl) (linearMap (ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ Y) y) =
      (reg) y := rfl

/-- A common compact local identity makes ordinary and completed restriction isomorphic. -/
def ordinaryCompletedRestrictionIso (hY : HasCommonCompactUnit D hD hDfin hP Y) :
    (OrdY) ≅ (CompY) := by
  let e := BalancedTensor.regularHomEquiv (action D hD hDfin hP Y)
    (fun t ↦ compactInclusion D hD hDfin P hP (CompactHecke.localUnit D hD t))
    (compactInclusion_rightUnit (P := P) D hD hDfin hP) hY
  refine isoOfBijective (ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ Y) ⟨?_, ?_⟩
  · intro v w h
    apply e.injective
    exact congrArg (incl) h
  · intro v
    obtain ⟨y, hy⟩ := e.surjective ((incl) v)
    refine ⟨y, ?_⟩
    apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ Y
    exact hy

variable {Y' : Representations.{u} P}

/-- Ordinary regular vectors are natural under coefficient morphisms. -/
theorem ordinaryRestrictionToCompleted_naturality (f : Y ⟶ Y') :
    (restrictCompactFunctor r).map f ≫
        ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ Y' =
      ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ Y ≫
        (completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ).map f := by
  apply Representations.hom_ext
  apply LinearMap.ext
  intro y
  apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ Y'
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  exact (action_intertwines D hD hDfin hP Y (linearMap f) (morphism_intertwines f) h y).symm.trans
    (completedRestrictionFunctor_map_apply D hD hDfin S hS hSfin r hP hQ f
      (linearMap (ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ Y) y) h).symm

/-- The two Bernstein reciprocity correspondences agree through the regular map. -/
theorem bernsteinHomEquivOfCommonUnit_comp_regular
    (hY : HasCommonCompactUnit D hD hDfin hP Y) (X : Representations.{u} Q)
    (f : (bernsteinFunctor D hD hDfin S hS hSfin r hP hQ).obj X ⟶ Y) :
    bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ Y hY X f ≫
        ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ Y =
      bernsteinCompletedHomEquiv D hD hDfin S hS hSfin r hP hQ X Y f := by
  apply Representations.hom_ext
  apply LinearMap.ext
  intro x
  apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ Y
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  exact (bernsteinHomEquivOfCommonUnit_apply D hD hDfin S hS hSfin r hP hQ Y hY X f x k).trans
    (bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ X Y f x k).symm

end ClassicalFPP.PairHecke
