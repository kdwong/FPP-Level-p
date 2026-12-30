import AlgebraicFPP.GeneratedDominance
import AlgebraicFPP.RealCoverDifferential

/-! Projection of a generated compact subgroup with prescribed tangent graph. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open ABPTV ABPTV.InvariantDifferentials

variable {A W : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing W] [HopfAlgebra ℝ W]
local notation "C" => ℂ ⊗[ℝ] A

theorem inflation_of_graph_map {R : Type} [CommRing R] [HopfAlgebra ℝ R]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (j : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] R)) (u : A →ₐc[ℝ] R)
    (ha : Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) u = j)
    (hj : Function.Bijective (coordinateTangentMap j)) :
    ∃ p : Inflation A R, p.pullℂ = j ∧ ∀ E, p.tangent E = coordinateTangentMap j E := by
  have hi := injective_of_surjective_differential hA hc j hj.2
  have hi' : Function.Injective u := by
    intro x y h
    apply scalar_injective A
    apply hi
    rw [← ha]
    change (1 : ℂ) ⊗ₜ[ℝ] u x = (1:ℂ) ⊗ₜ[ℝ] u y
    rw [h]
  let e := LieEquiv.ofBijective (coordinateTangentMap j) hj
  have hd (E) : (tangentFunctional (ℂ ⊗[ℝ] R) E).comp
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) u).toCoalgHom.toLinearMap =
        tangentFunctional (C) (e E) := by
    rw [ha]
    exact (coordinateTangentMap_functional j E).symm
  exact ⟨⟨u,hi',e,hd⟩,ha,fun _ ↦ rfl⟩

theorem tangent_graph_bijective {F D E : Type} [CommRing F] [HopfAlgebra ℂ F]
    [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    (f : F →ₐc[ℂ] D) (s : D →ₐc[ℂ] E)
    (U : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ D))
    (hs : Function.Surjective s) (ht : ∀ E, coordinateTangentMap s E ∈ U)
    (hl : ∀ D ∈ U, ∃ E, coordinateTangentMap s E = D)
    (hu : ∀ t, ∃! D, D ∈ U ∧ coordinateTangentMap f D = t) :
    Function.Bijective (coordinateTangentMap (s.comp f)) := by
  let j := s.comp f
  have he (E) : coordinateTangentMap j E =
      coordinateTangentMap f (coordinateTangentMap s E) := by
    unfold j
    rw [coordinateTangentMap_comp,LieHom.comp_apply]
  change Function.Bijective (coordinateTangentMap j)
  constructor
  · intro X Y h
    rw [he,he] at h
    have hh := (hu (coordinateTangentMap f (coordinateTangentMap s Y))).unique ⟨ht X,h⟩ ⟨ht Y,rfl⟩
    apply tangentFunctional_injective
    apply LinearMap.ext
    intro a
    obtain ⟨a,rfl⟩ := hs a
    have h₀ := congrArg (fun v ↦ tangentFunctional D v a) hh
    rw [coordinateTangentMap_functional,coordinateTangentMap_functional] at h₀
    exact h₀
  intro t
  obtain ⟨D,⟨hD,rfl⟩,_⟩ := hu t
  obtain ⟨E,hE⟩ := hl D hD
  exact ⟨E,by rw [he,hE]⟩

end ClassicalFPP.CompactFactor
