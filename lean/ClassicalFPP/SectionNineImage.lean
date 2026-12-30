import ClassicalFPP.SectionNineSimple
import ClassicalFPP.FirstLevel
import SharedGK.Subquotients.SubquotientCriterion

/-! Passing the sign to the spherical quotient in the category of ABPTV. -/
noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.SectionNine

universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {I J : HC.{u} P} {n : ℕ} {d : ℝ} {ν : Fin (n+1) → ℝ}

/-- The image under a morphism of the evaluation of a compact intertwiner. -/
theorem evaluation_mem (q : I ⟶ J) {τ : Representation ℂ K W}
    (f : τ.IntertwiningMap I.obj.compactAction) (w : W) :
    GK.linear q.hom (f w) ∈ isotypic τ J.obj.compactAction := by
  let u : I.obj.compactAction.IntertwiningMap J.obj.compactAction :=
    ⟨GK.linear q.hom, fun k ↦ LinearMap.ext (GK.group q.hom k)⟩
  exact ⟨(u.comp f) ⊗ₜ[ℂ] w, rfl⟩

/-- A negative trace on a multiplicity space gives a negative vector in
the corresponding full isotypic subspace of the quotient. -/
theorem negative_of_trace (q : I ⟶ J) {τ : Representation ℂ K W}
    (H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ)
    (f : τ.IntertwiningMap I.obj.compactAction) {r : ℕ} (basis : Fin r → W)
    (h : ∑ j, (H (GK.linear q.hom (f (basis j))) (GK.linear q.hom (f (basis j)))).re < 0) :
    ∃ v ∈ isotypic τ J.obj.compactAction, (H v v).re < 0 := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonneg fun j _ ↦ hn _ (evaluation_mem q f (basis j)))

/-- Lemma 9.1 with the spherical compact reciprocity maps, differential
identities, Hermitian symmetry, and the image pairing specified. The scale
of the image pairing is positive in the normalization on the spherical line. -/
theorem spherical_quotient (q : I ⟶ J) (τ : Representation ℂ K W)
    (H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ)
    (F : SphericalOperators n d) (hd : 0 < d)
    (hw : ∀ i, ν (Fin.rev i) = -ν i) (hν : Antitone ν)
    (i : Fin n) (hi : d < ν i.castSucc - ν i.succ)
    (b : LinearMap.BilinForm ℝ (Diagonal n))
    (hc : Continuous fun p : Diagonal n × Diagonal n ↦ b p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (hs : ∀ ξ, Antitone ξ → (∀ j, ξ (Fin.rev j) = -ξ j) →
      ∀ v u, b (F.normalized Fin.revPerm ξ v) u = b (F.normalized Fin.revPerm ξ u) v)
    (reciprocity : Diagonal n → τ.IntertwiningMap I.obj.compactAction)
    {r : ℕ} (basis : Fin r → W) {c : ℝ} (hpos : 0 < c)
    (himage : ∀ x, (∑ j, (H (GK.linear q.hom (reciprocity x (basis j)))
        (GK.linear q.hom (reciprocity x (basis j)))).re) =
      c * b (F.normalized Fin.revPerm ν x) x) :
    ∃ v ∈ isotypic τ J.obj.compactAction, (H v v).re < 0 := by
  obtain ⟨x, hx⟩ := F.negative hd hw hν i hi b hc hp hs
  exact negative_of_trace q H (reciprocity x) basis
    ((himage x).trans_lt (mul_neg_of_pos_of_neg hpos hx))

end ClassicalFPP.SectionNine
