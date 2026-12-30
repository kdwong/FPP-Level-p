import AlgebraicFPP.CharacterConstituentMultiplicity
import AlgebraicFPP.TwoTypesCharacter
import ClassicalFPP.ComplexPointHom

/-! The actual character constituent of an admissible ordinary series. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {M J : HC.{0} R.pair} {μ : CompactType A}
  (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hb : ∀ k v, b (R.action μ.action k v) = R.point k (η : ℂ ⊗[ℝ] A) * b v)

local notation "Z" => inCoordinates R J
local notation "A₁" => ℂ ⊗[ℝ] A

include hb in
/-- In an admissible module separated by translates of one
functional, a normalized copy of the character identifies one line
and gives a simple Harish-Chandra subquotient containing it. -/
theorem character_constituent_of_evaluation
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (S : Representations.{0} P) (haS : FiniteTypeMultiplicities S.coaction)
    (f : Module.Dual ℂ S.V)
    (hs : ∀ x y, (∀ k, f (S.compactAction k x) = f (S.compactAction k y)) → x = y)
    (hj : letI := μ.action
          letI := S.coaction
          ∃ j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) S.V,
            f (j (b.symm 1)) = 1) :
    μ.OccursOnce S.coaction ∧
      ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient S ∧
        μ.Occurs (inCoordinates R J).coaction ∧ μ.OccursOnce (inCoordinates R J).coaction := by
  let ψ : R.K →* ℂ :=
    (Units.coeHom ℂ).comp ((evaluateGroupLike η).comp R.pointsEquiv.toMonoidHom)
  have hz (k : R.K) : R.action μ.action k (b.symm 1) = ψ k • b.symm 1 := by
    apply b.injective
    rw [hb,map_smul,smul_eq_mul]
    rfl
  let i := twoTypesInclusion S μ.action μ.action haS
  have hi : Function.Injective (GK.linear i) := twoTypesInclusion_injective S μ.action μ.action haS
  obtain ⟨F,hF,hf⟩ := twoTypes_character S μ.action μ.action haS f (b.symm 1) ψ hz hj
  have hψ (k) : F.character k = R.point k (η : A₁) := by rw [hF]; rfl
  have hs' (v w) (h : ∀ k, F.value ((twoTypesHC S μ.action μ.action haS).obj.compactAction k v) =
      F.value ((twoTypesHC S μ.action μ.action haS).obj.compactAction k w)) : v = w := by
    apply hi
    apply hs
    intro k
    rw [← GK.group,← GK.group]
    exact (hf _).symm.trans ((h k).trans (hf _))
  obtain ⟨_,Y,hY,⟨U,j,q,hj',hq⟩,hy⟩ := character_constituent b η hb F hs' hψ ha
  letI := hj'
  letI : Mono i := GK.mono_of_injective i hi
  refine ⟨?_,Y,hY,⟨U,j ≫ i,q,inferInstance,hq⟩,hy⟩
  let z := GK.linear i F.vector
  have he (k : R.K) : S.compactAction k z = R.point k (η : A₁) • z := by
    unfold z
    rw [← GK.group,F.eigen,hψ,map_smul]
  have hn : z ≠ 0 := fun h ↦ F.vector_ne_zero (hi (h.trans (map_zero _).symm))
  refine (occursOnce_of_eigenline (J := S) b η hb z hn he ?_).2
  intro v hv
  refine ⟨f v,hs _ _ ?_⟩
  intro k
  have hfz : f z = 1 := (hf F.vector).symm.trans F.normalized
  simp only [hv,map_smul,he,hfz,smul_eq_mul,mul_one,one_mul,mul_comm]

end ABPTV

end ClassicalFPP
