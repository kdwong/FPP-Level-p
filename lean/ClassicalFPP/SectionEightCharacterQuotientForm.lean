import ClassicalFPP.SectionEightOppositeHermitian
import AlgebraicFPP.CharacterFormDescent
import AlgebraicFPP.CharacterIsotypicPositive
import AlgebraicFPP.CharacterCyclicQuotient

/-! A positive determinant line on the simple quotient of the character-generated submodule. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
namespace ClassicalFPP.SectionEight
open ABPTV RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {R : P.Presentation}
  {M N J : HC.{0} R.pair} {n : ℕ}
namespace OppositePairing
variable {γ : PairConjugation P} (B : OppositePairing R γ N M)

/-- The quotient retaining the character carries an invariant Hermitian
form positive on its entire character space. The projection is taken
from the cyclic submodule of the ordinary series. -/
theorem form_on_character_quotient
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (p : M ⟶ N)
    (F : CharacterCoefficient R M)
    (hs : ∀ v w, (∀ k, F.value (M.obj.compactAction k v) =
      F.value (M.obj.compactAction k w)) → v = w)
    (h₁ : B.form (GK.linear p.hom F.vector) F.vector = 1)
    {μ : CompactType A} (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
    (hb : ∀ k v, b (R.action μ.action k v) = F.character k * b v)
    (q : F.cyclicModule ⟶ J) (hq : Function.Surjective (GK.linear q.hom))
    (hn : GK.linear q.hom F.generator ≠ 0) :
    ∃ G : (inCoordinates R J).InvariantHermitianForm γ, G.toForm ≠ 0 ∧
      ∀ v : μ.isotypic (inCoordinates R J).coaction, v.val ≠ 0 → 0 < (G.toForm v v).re := by
  obtain ⟨H,hH⟩ := B.normalized_form p F.vector h₁
  let i : inCoordinates R F.cyclicModule ⟶ inCoordinates R M := F.cyclicInclusion.hom
  have hu : (H.pullback i).toForm F.generator F.generator = 1 := hH
  obtain ⟨G,hG⟩ := descend_character_form ha q hq F.character F.generator F.generator_eigen
    (fun x h ↦ ⟨_,F.generator_line hs x h⟩) F.generator_cyclic hn (H.pullback i) hu
  have hg := (hG F.generator F.generator).trans hu
  refine ⟨G,?_,character_isotypic_positive b F.character hb G _ hg ?_⟩
  · intro hz
    rw [hz] at hg
    exact zero_ne_one hg
  intro v hv
  letI := compact_semisimple R ha F.cyclicModule
  obtain ⟨w,hw,hw'⟩ := lift_character q hq F.character v hv
  exact ⟨_,hw.symm.trans ((congrArg (GK.linear q.hom) (F.generator_line hs w hw')).trans
    (map_smul _ _ _))⟩

end OppositePairing

end ClassicalFPP.SectionEight
