import AlgebraicFPP.CompactEigenlineMultiplicity
import AlgebraicFPP.CharacterCyclicQuotient
import AlgebraicFPP.CharacterLift
import AlgebraicFPP.FixedLineQuotient

/-! Multiplicity one in the constituent containing a compact character. -/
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
variable (F : CharacterCoefficient R M)
  (hs : ∀ v w, (∀ k, F.value (M.obj.compactAction k v) =
      F.value (M.obj.compactAction k w)) → v = w)
  (he : ∀ k, F.character k = R.point k (η : ℂ ⊗[ℝ] A))

include hs hb he in
/-- If compact translates of the coefficient separate vectors, the
prescribed character occurs once in the whole module and once in the
simple quotient of its cyclic submodule. -/
theorem character_constituent (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    μ.OccursOnce (inCoordinates R M).coaction ∧
      ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient M.obj ∧
        μ.Occurs (inCoordinates R J).coaction ∧ μ.OccursOnce (inCoordinates R J).coaction := by
  have hM : μ.OccursOnce (inCoordinates R M).coaction := by
    refine (occursOnce_of_eigenline (J := inCoordinates R M) b η hb F.vector F.vector_ne_zero
      (fun k ↦ by rw [F.eigen,he]) ?_).2
    intro v hv
    exact ⟨F.value v,F.eigenline hs v (fun k ↦ by rw [hv,he])⟩
  obtain ⟨Y,q,hY,hq,hn,hv,_,hy⟩ := F.cyclic_quotient hs
  refine ⟨hM,Y,hY,hy,occursOnce_of_eigenline (J := inCoordinates R Y) b η hb _ hn
    (fun k ↦ by rw [hv,he]) ?_⟩
  intro v h
  letI := compact_semisimple R ha F.cyclicModule
  obtain ⟨w,hw,hw'⟩ := lift_character q hq F.character v (fun k ↦ by rw [h,he])
  refine ⟨F.value (GK.linear F.cyclicInclusion.hom w),?_⟩
  exact hw.symm.trans ((congrArg (GK.linear q.hom) (F.generator_line hs w hw')).trans
    (map_smul _ _ _))

end ABPTV

end ClassicalFPP
