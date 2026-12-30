import SharedGK.Modules.Basic
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.PointRepresentation

noncomputable section
open TauCeti.Comodule Langlands.RealCoveringGroups WithConv
namespace ClassicalFPP.RationalComodule

variable {B V : Type} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

/-- A point in the kernel of a representation with injective differential
fixes each tangent vector under conjugation. -/
theorem conjugate_eq_of_point_kernel (c : TauCeti.Comodule ℂ B V)
    (hd : letI := c
      Function.Injective (lieAction (B := B) V))
    (p : WithConv (B →ₐ[ℂ] ℂ)) (hp : pointRepresentation c p = 1)
    (t : AlgebraicGroupLieAlgebra ℂ B) : conjugateTangent p t = t := by
  letI := c
  have he (x : V) : atPoint p.ofConv c x = x := LinearMap.congr_fun hp x
  apply hd
  apply LinearMap.ext
  intro v
  simpa only [he] using lieAction_conjugate_atPoint c p t v

/-- A point acting trivially on the tangent algebra of a connected group
acts by a scalar on every irreducible finite-dimensional module. -/
theorem scalar_of_conjugate_eq [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    [FiniteDimensional ℂ V] (hB : AlgebraicPointsSeparate B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (hp : ∀ t, conjugateTangent p t = t)
    (c : TauCeti.Comodule ℂ B V)
    (hs : letI := c
      Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤) :
    ∃ z : ℂ, ∀ v, atPoint p.ofConv c v = z • v := by
  letI := c
  let f := atPoint p.ofConv c
  have hf := colinear_of_lieIntertwining_of_connected hB hc f (by
    intro t v
    have he := lieAction_conjugate_atPoint c p t v
    rw [hp t] at he
    exact he.symm)
  obtain ⟨z,hz⟩ := simple_endomorphism_scalar hB c hs ⟨f,hf⟩
  exact ⟨z,fun v ↦ LinearMap.congr_fun hz v⟩

end ClassicalFPP.RationalComodule
