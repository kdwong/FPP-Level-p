import ClassicalFPP.SectionEightAreaTrace
import ClassicalFPP.SectionEightReciprocity
import ClassicalFPP.PairHermitianFormDescent

/-! Descent of the pairing of the two opposite principal series to the
simple quotient and its restriction to the two specified compact types. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
namespace ClassicalFPP.SectionEight
open ABPTV Signed PlaneOperators SectionNine RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {R : P.Presentation}
  {M N J : HC.{0} R.pair} {n : ℕ}

/-- Invariance of the duality between the opposite inducing series. -/
structure OppositePairing (R : P.Presentation) (γ : PairConjugation P)
    (N M : HC.{0} R.pair) where
  form : N.obj.V →ₗ⋆[ℂ] M.obj.V →ₗ[ℂ] ℂ
  lie (x : g) (v : N.obj.V) (w : M.obj.V) :
    form (N.obj.lieAction x v) w = form v (-M.obj.lieAction (γ.lie x) w)
  compact (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (v : N.obj.V) (w : M.obj.V) :
    form (atPoint (γ.coordinate.point k).ofConv (inCoordinates R N).coaction v)
      (atPoint k.ofConv (inCoordinates R M).coaction w) = form v w

namespace OppositePairing
variable {γ : PairConjugation P} (B : OppositePairing R γ N M)
  (p : M ⟶ N) (q : M ⟶ J)

def pullback (hs : (B.form.comp (GK.linear p.hom)).IsSymm) :
    (inCoordinates R M).InvariantHermitianForm γ where
  toForm := B.form.comp (GK.linear p.hom)
  hermitian := hs
  lieInvariant x v w := by
    change B.form (GK.linear p.hom (M.obj.lieAction x v)) w = _
    rw [GK.lie]
    exact B.lie x _ _
  compactInvariant k v w := by
    let f : inCoordinates R M ⟶ inCoordinates R N := p.hom
    change B.form (Representations.linearMap f
      (atPoint (γ.coordinate.point k).ofConv (inCoordinates R M).coaction v))
      (atPoint k.ofConv (inCoordinates R M).coaction w) = _
    rw [← atPoint_natural (γ.coordinate.point k).ofConv (Representations.linearMap f)
      (Representations.morphism_intertwines f).2.symm v]
    exact B.compact k _ _

/-- The long operator need only vanish on the kernel of the quotient.
A positive coefficient on the inducing line proves surjectivity. -/
theorem descend (hJ : Simple J) (hs : (B.form.comp (GK.linear p.hom)).IsSymm)
    (hk : ∀ v, GK.linear q.hom v = 0 → GK.linear p.hom v = 0)
    (u : M.obj.V) (hu : 0 < (B.form (GK.linear p.hom u) u).re) :
    ∃ H : (inCoordinates R J).InvariantHermitianForm γ, ∀ v w,
      H.toForm (GK.linear q.hom v) (GK.linear q.hom w) = B.form (GK.linear p.hom v) w := by
  let f : inCoordinates R M ⟶ inCoordinates R J := q.hom
  have hf : q.hom ≠ 0 := by
    intro h
    have he := hk u (by rw [h]; rfl)
    rw [he,map_zero,LinearMap.zero_apply,Complex.zero_re] at hu
    exact lt_irrefl _ hu
  have := (HC.simple_iff J).mp hJ
  have := epi_of_nonzero_to_simple hf
  have hq : Function.Surjective (Representations.linearMap f) := GK.surjective q.hom
  have zero (v : M.obj.V) (hv : GK.linear q.hom v = 0) (w : M.obj.V) :
      (B.pullback p hs).toForm v w = 0 := by
    change B.form (GK.linear p.hom v) w = 0
    rw [hk v hv,map_zero,LinearMap.zero_apply]
  obtain ⟨H,hH,_⟩ := (B.pullback p hs).exists_descendedForm f hq zero
  exact ⟨H,hH⟩

/-- The comparison used in Lemma 8.1 follows from one product of rank-one
maps and the values of the invariant pairing on individual plane maps. -/
theorem comparison {x : Fin (n+1) → ℝ} {δ : ℕ} {t ε a s : ℝ}
    (hx : Antitone x) (hn : ∀ j, 0 ≤ x j) (ht : |t| ≤ 1/2) (hε : ε*t = -|t|)
    (hJ : Simple J) (hs : (B.form.comp (GK.linear p.hom)).IsSymm)
    (hk : ∀ v, GK.linear q.hom v = 0 → GK.linear p.hom v = 0)
    {U τ : CompactType A} (u : (R.action U.action).IntertwiningMap M.obj.compactAction)
    (z : Fin U.dim → ℂ) (hu : 0 < (B.form (GK.linear p.hom (u z)) (u z)).re)
    {V : Fin (n+1) → (R.action τ.action).IntertwiningMap M.obj.compactAction}
    {Z : Fin (n+1) → (R.action τ.action).IntertwiningMap N.obj.compactAction}
    (h : AreaFactorization x (1/2 + δ + ε*t) a V (longest n) N p Z)
    (hpos : 0 < s)
    (orth : ∀ i j, (∑ k : Fin τ.dim,
      (B.form (Z i (Pi.single k 1)) (V j (Pi.single k 1))).re) = if i = j then s else 0) :
    Nonempty (PlaneComparison R γ J U τ x δ t ε) := by
  have hc : 0 ≤ 1/2 + (δ:ℝ) + ε*t := by linarith [Nat.cast_nonneg (α := ℝ) δ]
  obtain ⟨H,hH⟩ := B.descend p q hJ hs hk (u z) hu
  have he := evaluation_mem q u z
  rw [inCoordinates_isotypic R J U] at he
  refine ⟨⟨M,q,H,⟨_,he⟩,?_,canonical n hc a,canonical_end hc a,areaMap V,s,hpos,?_⟩⟩
  · exact (congrArg Complex.re (hH _ _)).symm ▸ hu
  intro y
  exact h.trace B.form (fun k : Fin τ.dim ↦ Pi.single k 1) hc hx hn q H.toForm hH orth y y

end OppositePairing
end ClassicalFPP.SectionEight
