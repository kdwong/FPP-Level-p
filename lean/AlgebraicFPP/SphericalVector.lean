import ClassicalFPP.TrivialRationalCompactType
import AlgebraicFPP.SphericalForm
import AlgebraicFPP.CharacterLift
import AlgebraicFPP.CharacterGeneration

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

open RationalComodule Representation

open SectionFive
namespace ABPTV

theorem trivial_compact_apply (k : R.K) (v : Fin 1 → ℂ) :
    R.action (trivialRationalCompactType A).action k v = v := by
  rw [R.action_apply]
  change LinearMap.tensorComponent (R.point k).toLinearMap (v ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A)) = v
  simp only [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]

theorem trivial_intertwiner (X : HC.{0} R.pair) (u : X.obj.V)
    (hu : ∀ k, X.obj.compactAction k u = u) :
    ∃ j : (R.action (trivialRationalCompactType A).action).IntertwiningMap X.obj.compactAction,
      j (fun _ ↦ 1) = u := by
  let f : (Fin 1 → ℂ) →ₗ[ℂ] X.obj.V := (LinearMap.proj (0 : Fin 1)).smulRight u
  have hi (k) : f.comp (R.action (trivialRationalCompactType A).action k) =
      (X.obj.compactAction k).comp f := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    refine (congrArg f (trivial_compact_apply R k v)).trans ?_
    let w : Fin 1 → ℂ := v
    change w 0 • u = X.obj.compactAction k (w 0 • u)
    rw [map_smul,hu]
  refine ⟨⟨f,hi⟩,?_⟩
  change (1 : ℂ) • u = u
  exact one_smul _ _

/-- In a standard module with a unique maximal submodule, the spherical
vector is cyclic if the simple quotient is spherical. -/
theorem spherical_standard_generator
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) {X J : HC.{0} R.pair}
    (q : X ⟶ J) (hq : Function.Surjective (GK.linear q.hom))
    (hmax : ∀ M : Submodule (jointActionAlgebra X.obj.compactAction X.obj.lieAction) X.obj.V,
      IsCoatom M → M.restrictScalars ℂ = LinearMap.ker (GK.linear q.hom))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (u : X.obj.V) (hu : ∀ k, X.obj.compactAction k u = u)
    (hline : ∀ x, (∀ k, X.obj.compactAction k x = x) → ∃ a : ℂ, x = a • u) :
    GK.linear q.hom u ≠ 0 ∧ cyclicSpace X.obj.lieAction u = ⊤ := by
  letI := compact_semisimple R ha X
  obtain ⟨v,hv,hv'⟩ := hs
  have hn := character_survives q hq (fun _ ↦ 1) v hv
    (by simpa only [one_smul] using hv') u
    (by simpa only [one_smul] using hline)
  exact ⟨hn,cyclicSpace_eq_top_of_unique_maximal q hmax u
    (fun k ↦ ⟨1,(hu k).trans (one_smul _ _).symm⟩) hn⟩

end ABPTV
end ClassicalFPP
