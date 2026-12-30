import ClassicalFPP.SectionTenFactorCenter

/-! Enveloping algebras of complementary commuting ideals. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [LieRing N] [LieAlgebra ℂ N] (E : N ≃ₗ⁅ℂ⁆ (L × M))

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "mapE" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "i₁" => (Algebra.TensorProduct.includeLeft : U L →ₐ[ℂ] U L ⊗[ℂ] U M)
local notation "i₂" => (Algebra.TensorProduct.includeRight : U M →ₐ[ℂ] U L ⊗[ℂ] U M)


private def generators : L × M →ₗ⁅ℂ⁆ (U L ⊗[ℂ] U M) := by
  let A := (i₁).toLieHom.comp ((ι).comp (LieHom.fst ℂ L M))
  let B := (i₂).toLieHom.comp ((ι).comp (LieHom.snd ℂ L M))
  refine { toLinearMap := A.toLinearMap + B.toLinearMap, map_lie' := ?_ }
  intro x y
  have hc (x y : L × M) : Commute (A x) (B y) :=
    (Commute.one_right (ι x.1 : U L)).tmul (Commute.one_left (ι y.2 : U M))
  have h₁ : ⁅A x,B y⁆ = 0 := sub_eq_zero.mpr (hc x y)
  have h₂ : ⁅B x,A y⁆ = 0 := sub_eq_zero.mpr (hc y x).symm
  change A ⁅x,y⁆ + B ⁅x,y⁆ = ⁅A x + B x,A y + B y⁆
  rw [A.map_lie,B.map_lie,add_lie,lie_add,lie_add,h₁,h₂,add_zero,zero_add]

private def separate : U (L × M) →ₐ[ℂ] (U L ⊗[ℂ] U M) :=
  UniversalEnvelopingAlgebra.lift ℂ generators

private def combine : (U L ⊗[ℂ] U M) →ₐ[ℂ] U (L × M) :=
  Algebra.TensorProduct.lift (inc (LieHom.inl ℂ L M)) (inc (LieHom.inr ℂ L M))
    envelopingProductFactors_commute

private theorem separate_ι (x : L × M) :
    separate (ι x) = (i₁) (ι x.1) + (i₂) (ι x.2) := by
  rw [separate,UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem separate_first : separate.comp (inc (LieHom.inl ℂ L M)) = (i₁) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change separate (inc (LieHom.inl ℂ L M) (ι x)) = (i₁) (ι x)
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,separate_ι]
  change (i₁) (ι x) + (i₂) (ι (0 : M)) = _
  rw [map_zero,map_zero,add_zero]

private theorem separate_second : separate.comp (inc (LieHom.inr ℂ L M)) = (i₂) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change separate (inc (LieHom.inr ℂ L M) (ι x)) = (i₂) (ι x)
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,separate_ι]
  change (i₁) (ι (0 : L)) + (i₂) (ι x) = _
  rw [map_zero,map_zero,zero_add]

private theorem combine_separate :
    combine.comp separate = AlgHom.id ℂ (U (L × M)) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  rintro ⟨x,y⟩
  change combine (separate (ι (x,y))) = ι (x,y)
  rw [separate_ι,map_add]
  change inc (LieHom.inl ℂ L M) (ι x) * inc (LieHom.inr ℂ L M) 1 +
    inc (LieHom.inl ℂ L M) 1 * inc (LieHom.inr ℂ L M) (ι y) = _
  rw [map_one,map_one,one_mul,mul_one,TauCeti.UniversalEnvelopingAlgebra.map_ι,
    TauCeti.UniversalEnvelopingAlgebra.map_ι,← map_add]
  simp

private theorem separate_combine :
    separate.comp combine = AlgHom.id ℂ (U L ⊗[ℂ] U M) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change separate (inc (LieHom.inl ℂ L M) a * inc (LieHom.inr ℂ L M) b) = a ⊗ₜ[ℂ] b
  rw [map_mul,show separate (inc (LieHom.inl ℂ L M) a) = (i₁) a from
    DFunLike.congr_fun separate_first a,show separate (inc (LieHom.inr ℂ L M) b) = (i₂) b from
    DFunLike.congr_fun separate_second b]
  simp

/-- Multiplication identifies the tensor product of the two enveloping
algebras with the enveloping algebra of the direct sum. -/
def envelopingFactors : (U L ⊗[ℂ] U M) ≃ₐ[ℂ] U N :=
  (AlgEquiv.ofAlgHom combine separate combine_separate separate_combine).trans (mapE E.symm)

theorem envelopingFactors_tmul (a : U L) (b : U M) :
    envelopingFactors E (a ⊗ₜ[ℂ] b) = inc (firstInclusion E) a * inc (secondInclusion E) b := by
  change (mapE E.symm).toAlgHom (inc (LieHom.inl ℂ L M) a * inc (LieHom.inr ℂ L M) b) = _
  rw [map_mul,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,firstInclusion,secondInclusion,
    TauCeti.UniversalEnvelopingAlgebra.map_comp,TauCeti.UniversalEnvelopingAlgebra.map_comp]
  rfl

end ClassicalFPP.SectionTen
