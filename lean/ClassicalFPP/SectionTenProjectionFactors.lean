import ClassicalFPP.SectionTenPositiveTerms
import ClassicalFPP.SectionTenCenterFactors

/-! The product of two opposite Cartan projections. -/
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

variable {A B H : Type*} [LieRing A] [LieAlgebra ℂ A] [LieRing B] [LieAlgebra ℂ B]
  [LieRing H] [LieAlgebra ℂ H] (F : H ≃ₗ⁅ℂ⁆ (A × B))
  (p : Z (U L) →ₐ[ℂ] U A) (q : Z (U M) →ₐ[ℂ] U B)

local notation "C₁" => centerInclusion (firstInclusion E) (first_spans E)
local notation "C₂" => centerInclusion (secondInclusion E) (second_spans E)


/-- Product of homomorphisms on the two enveloping centres. -/
def projectionFactors : Z (U N) →ₐ[ℂ] U H :=
  ((envelopingFactors F).toAlgHom.comp (Algebra.TensorProduct.map p q)).comp
    (centerFactors E).symm.toAlgHom

theorem projectionFactors_mul (x : Z (U L)) (y : Z (U M)) :
    projectionFactors E F p q ((C₁) x * (C₂) y) =
      inc (firstInclusion F) (p x) * inc (secondInclusion F) (q y) := by
  rw [← centerFactors_tmul]
  change envelopingFactors F (Algebra.TensorProduct.map p q
    ((centerFactors E).symm (centerFactors E (x ⊗ₜ[ℂ] y)))) = _
  rw [AlgEquiv.symm_apply_apply,Algebra.TensorProduct.map_tmul,envelopingFactors_tmul]

/-- The tensor product of the two projections satisfies the one-sided
congruence for the product positive system. -/
theorem projectionFactors_congruence (m : LieSubalgebra ℂ L) (n : LieSubalgebra ℂ M)
    (r : LieSubalgebra ℂ N) (i : A →ₗ⁅ℂ⁆ L) (j : B →ₗ⁅ℂ⁆ M) (k : H →ₗ⁅ℂ⁆ N)
    (hm : ∀ x : m, firstInclusion E x.val ∈ r)
    (hn : ∀ x : n, secondInclusion E x.val ∈ r)
    (hi : ∀ x, firstInclusion E (i x) = k (firstInclusion F x))
    (hj : ∀ x, secondInclusion E (j x) = k (secondInclusion F x))
    (hp : ∀ z : Z (U L), z.val - inc i (p z) ∈ positiveTerms m)
    (hq : ∀ z : Z (U M), z.val - inc j (q z) ∈ positiveTerms n)
    (z : Z (U N)) : z.val - inc k (projectionFactors E F p q z) ∈ positiveTerms r := by
  induction z using center_induction E with
  | h₀ => simp
  | hadd x y hx hy =>
    rw [map_add,map_add,Subalgebra.coe_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | hmul x y =>
    rw [projectionFactors_mul,map_mul]
    exact positiveTerms_product r _ _
      (positiveTerms_factor m r _ (first_spans E) hm i k _ hi x _ (hp x))
      (positiveTerms_factor n r _ (second_spans E) hn j k _ hj y _ (hq y))

/-- Evaluation of an enveloping algebra homomorphism on the image of a
Lie algebra map. -/
theorem eval_comp (φ : H →ₗ⁅ℂ⁆ ℂ) (f : A →ₗ⁅ℂ⁆ H) (μ : A →ₗ⁅ℂ⁆ ℂ)
    (he : ∀ x, φ (f x) = μ x) (u : U A) :
    UniversalEnvelopingAlgebra.lift ℂ φ (inc f u) = UniversalEnvelopingAlgebra.lift ℂ μ u := by
  have e : (UniversalEnvelopingAlgebra.lift ℂ φ).comp (inc f) =
      UniversalEnvelopingAlgebra.lift ℂ μ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change UniversalEnvelopingAlgebra.lift ℂ φ (inc f (ι x)) =
      UniversalEnvelopingAlgebra.lift ℂ μ (ι x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply,he]
  exact DFunLike.congr_fun e u

end ClassicalFPP.SectionTen
