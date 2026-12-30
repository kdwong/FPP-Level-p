import AlgebraicFPP.ExponentialFactor
import AlgebraicFPP.GeneratedLeviMap

/-! Closed subgroups containing the prescribed tangent directions. -/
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

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

variable {F J : Type} [CommRing F] [HopfAlgebra ℂ F] [CommRing J] [HopfAlgebra ℂ J]
  (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
  (f : F →ₐc[ℂ] (ℂ ⊗[ℝ] A)) (r : F →ₐc[ℂ] J) (hr : Function.Surjective r)
  (ht : ∀ D ∈ U, ∃ E, coordinateTangentMap r E = coordinateTangentMap f D)

include hr ht in
/-- The image of the generated subgroup is contained in the prescribed
closed subgroup as soon as its generating directions are. -/
theorem generated_factors :
    ∃ a : J →ₐc[ℂ] (ℂ ⊗[ℝ] coordinate U), a.comp r = (restrict U).comp f := by
  let j := pointPullback (F := ℂ) r
  let p := (pointPullback (F := ℂ) f).comp (complexPointHom A)
  have hl : generated U ≤ j.range.comap p := by
    unfold generated
    apply (Subgroup.closure_le (j.range.comap p)).mpr
    rintro _ ⟨D,Z,t,hD,hZ,rfl⟩
    obtain ⟨E,hE⟩ := ht D hD
    have hd : Exponential D t (complexPoint A (exponentialPoint Z t).ofConv) := hZ.expansion t
    have he := hd.precomp f
    rw [← hE] at he
    obtain ⟨q,hq⟩ := Exponential.factor r hr he
    exact ⟨toConv q,WithConv.ext hq⟩
  apply SectionTen.bialgebra_factor r hr ((restrict U).comp f)
  intro x hx
  change r x = 0 at hx
  change restrict U (f x) = 0
  apply (restriction_eq_zero (generated U) (f x)).mpr
  intro k
  obtain ⟨q,hq⟩ := hl k.property
  have he : q.ofConv (r x) = complexPoint A k.val.ofConv (f x) :=
    congrArg (fun v : WithConv (F →ₐ[ℂ] ℂ) ↦ v.ofConv x) hq
  exact he.symm.trans ((congrArg q.ofConv hx).trans (map_zero _))

end ClassicalFPP.CompactFactor
