import SharedGK.Modules.Basic
import AlgebraicFPP.CompactGeneratedImage

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ClassicalFPP.Representations
universe u v
variable {B g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)
  {G W I : Representations.{u} P} {ι : Type v}
  (T : ι → Representations.{u} Q)
local notation "R" => restrictLieFunctor j hj ha

/-- The comparison image has the full indicated multiplicities. The
map from the generating submodule is injective on the same spaces. -/
theorem exists_comparison_image_of_lifts (k : G ⟶ W) (a : W ⟶ I)
    (hk : Function.Injective (linearMap k))
    (hlift : ∀ n, Function.Surjective (fun r : T n ⟶ (R).obj G ↦ r ≫ (R).map k))
    (hiso : ∀ n, Function.Bijective (fun r : T n ⟶ (R).obj W ↦ r ≫ (R).map a)) :
    ∃ (Y : Representations.{u} P) (q : G ⟶ Y) (i : Y ⟶ I),
      Function.Surjective (linearMap q) ∧ Function.Injective (linearMap i) ∧
      k ≫ a = q ≫ i ∧
      (∀ n, Function.Injective (fun r : T n ⟶ (R).obj G ↦ r ≫ (R).map q)) ∧
      (∀ n, Function.Bijective (fun r : T n ⟶ (R).obj Y ↦ r ≫ (R).map i)) := by
  obtain ⟨Y,q,i,hq,hi,hqi⟩ := exists_joint_image_factorization (k ≫ a)
  refine ⟨Y,q,i,hq,hi,hqi.symm,?_,?_⟩
  · exact fun n ↦ compact_image_injective (R) (T n) k a q i hqi
      (mono_of_injective ((R).map k) hk) (hiso n).injective
  · exact fun n ↦ compact_image_bijective (R) (T n) k a q i hqi
      (mono_of_injective ((R).map i) hi) (hlift n) (hiso n).surjective

end ClassicalFPP.Representations
