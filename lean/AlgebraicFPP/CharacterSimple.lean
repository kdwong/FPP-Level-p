import AlgebraicFPP.CharacterQuotient

/-! A simple quotient retaining the prescribed character and the equality of all maximal kernels. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : HC.{0} P)

theorem character_simple_quotient (χ : K → ℂ) (u : X.obj.V) (hu₀ : u ≠ 0)
    (hu : ∀ k, X.obj.compactAction k u = χ k • u)
    (hline : ∀ y, (∀ k, X.obj.compactAction k y = χ k • y) → ∃ z : ℂ, y = z • u)
    (hgen : cyclicSpace X.obj.lieAction u = ⊤) :
    ∃ (J : HC.{0} P) (q : X ⟶ J), Simple J ∧ Function.Surjective (GK.linear q.hom) ∧
      GK.linear q.hom u ≠ 0 ∧
      (∀ k, J.obj.compactAction k (GK.linear q.hom u) = χ k • GK.linear q.hom u) ∧
      ∀ M : Submodule (jointActionAlgebra X.obj.compactAction X.obj.lieAction) X.obj.V,
        IsCoatom M → M.restrictScalars ℂ = LinearMap.ker (GK.linear q.hom) := by
  obtain ⟨N,hN,hn⟩ := greatest_of_character X.obj χ u hu₀ hu hline hgen
  let Y := GK.quotient (X := X.obj) N
  let p : X.obj ⟶ Y := GK.projection N
  have hp : Function.Surjective (GK.linear p) := N.toSubmodule.mkQ_surjective
  haveI : Epi p := GK.epi_of_surjective p hp
  let J : HC.{0} P := ⟨Y,(Langlands.HarishChandra.harishChandra P).prop_of_epi p X.property⟩
  have hs : Simple J := (HC.simple_iff J).mpr (quotient_simple_of_greatest X.obj N hN)
  have hk : LinearMap.ker (GK.linear p) = N.toSubmodule := projection_kernel X.obj N
  refine ⟨J,ObjectProperty.homMk p,hs,hp,?_,?_,?_⟩
  · intro he
    apply hn
    change u ∈ N.toSubmodule
    rw [← hk,LinearMap.mem_ker]
    exact he
  · intro k
    change Y.compactAction k (GK.linear p u) = χ k • GK.linear p u
    rw [← GK.group,hu,map_smul]
  exact fun M hM ↦ (coatom_eq_greatest X.obj N hN M hM).trans hk.symm

end ClassicalFPP.ABPTV
