import AlgebraicFPP.GeneratedRealSubgroup
import AlgebraicFPP.CompactPointSurjection
import AlgebraicFPP.ConnectedCoordinateDifferential

/-! Surjectivity on a compact group from real one-parameter
subgroups whose tangent directions span the complex Lie algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule CompactFactor

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B)
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)


variable (K : CompactRealization A)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
  (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
  (hu : Submodule.span ℂ U = ⊤)

include K hc hu in
theorem separating_of_spanning_curves (S : Subgroup (G))
    (h : ∀ D ∈ U, ∃ Z, RealLift D Z ∧ ∀ t, exponentialPoint Z t ∈ S) :
    SeparatingPointFamily (fun k : S ↦ complexPoint A k.val.ofConv) := by
  have hT : Function.Surjective (coordinateTangentMap (restriction S)) := by
    change Function.Surjective (coordinateTangentMap (restriction S)).toLinearMap
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← hu,Submodule.span_le]
    intro D hD
    obtain ⟨Z,hZ,hz⟩ := h D hD
    have hh : LinearMap.ker (restriction S).toCoalgHom.toLinearMap ≤
        LinearMap.ker (tangentFunctional (B) D) := by
      intro a ha
      have he := (restriction_eq_zero S a).mp ha
      have hf : (fun t ↦ complexPoint A (exponentialPoint Z t).ofConv a) = fun _ ↦ 0 :=
        funext fun t ↦ he ⟨_,hz t⟩
      have hd := hZ.derivative a
      rw [hf] at hd
      exact hd.unique (hasDerivAt_const 0 (0 : ℂ))
    obtain ⟨E,hE⟩ := exists_tangentFunctional_descend (restriction S) (surjective S) D hh
    refine ⟨E,?_⟩
    apply tangentFunctional_injective
    exact (coordinateTangentMap_functional (restriction S) E).trans hE
  have hi := injective_of_surjective_differential K.algebraicPoints hc (restriction S) hT
  intro a b he
  apply hi
  rw [← sub_eq_zero,← map_sub,restriction_eq_zero]
  exact fun k ↦ by rw [map_sub,he k,sub_self]

include hc hu in
theorem surjective_of_spanning_curves
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    (p : H →* K.K) (hp : Continuous p)
    (hk : ∀ k, K.point k = 1 → ∃ h, p h = k)
    (h : ∀ D ∈ U, ∃ Z, RealLift D Z ∧ ∀ t, ∃ g, K.point (p g) = exponentialPoint Z t) :
    Function.Surjective p := by
  let q := K.point.comp p
  have hs := K.separating_of_spanning_curves hc U hu q.range h
  let L : CompactRealization A :=
    { K := H
      point := q
      separating := by
        intro a b he
        apply hs
        rintro ⟨_,g,rfl⟩
        exact he g
      regular := fun a ↦ (K.regular a).comp hp }
  intro k
  obtain ⟨g,hg⟩ := L.point_onto (K.point k)
  change K.point (p g) = K.point k at hg
  obtain ⟨u,hu'⟩ := hk (k * (p g)⁻¹) (by rw [map_mul,map_inv,hg,mul_inv_cancel])
  exact ⟨u*g,by rw [map_mul,hu',inv_mul_cancel_right]⟩

end ClassicalFPP.ABPTV.CompactRealization
