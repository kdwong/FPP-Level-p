import ClassicalFPP.SymmetricPowerAlgebra
import ClassicalFPP.SymmetricHomogeneousFinite
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Fin

/-! Symmetric tensor powers and the homogeneous pair coefficients. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SymmetricPowerAlgebra

private theorem monomial_multiset_prod {I : Type*} (d : I →₀ ℕ) :
    (d.toMultiset.map (MvPolynomial.X : I → MvPolynomial I ℂ)).prod = monomial d 1 := by
  classical
  refine d.induction ?_ ?_
  · simp
  · intro i k d _ _ hd
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, ← Multiset.coe_mapAddMonoidHom,
      map_nsmul]
    change (k • ({X i} : Multiset (MvPolynomial I ℂ))).prod *
      (d.toMultiset.map (MvPolynomial.X : I → MvPolynomial I ℂ)).prod = _
    rw [Multiset.prod_nsmul,
      Multiset.prod_singleton, hd, X_pow_eq_monomial, monomial_mul, one_mul]

private theorem exists_monomial_product {I : Type*} (n : ℕ) (d : I →₀ ℕ)
    (hd : d.degree = n) :
    ∃ v : Fin n → I, (∏ i, (X (v i) : MvPolynomial I ℂ)) = monomial d 1 := by
  classical
  let l := d.toMultiset.toList
  have hl : l.length = n := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    exact hd
  obtain ⟨v, hv⟩ : ∃ v : Fin n → I, List.ofFn v = l := by
    rw [← hl]
    exact ⟨l.get, List.ofFn_get l⟩
  refine ⟨v, ?_⟩
  calc
    (∏ i, (X (v i) : MvPolynomial I ℂ)) = (List.ofFn (fun i ↦ (X (v i) : MvPolynomial I ℂ))).prod :=
      List.prod_ofFn.symm
    _ = (l.map X).prod := by rw [List.ofFn_comp', hv]
    _ = (d.toMultiset.map (MvPolynomial.X : I → MvPolynomial I ℂ)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = monomial d 1 := monomial_multiset_prod d

end SymmetricPowerAlgebra

namespace Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
local notation "S" => SymmetricAlgebra ℂ X.V
local notation "ι" => SymmetricAlgebra.ι ℂ X.V
local notation "E" => SymmetricAlgebraDerivation.extension (LinearMap.id : Module.End ℂ X.V)

private theorem euler_prod_generators (n : ℕ) (v : Fin n → X.V) :
    E (∏ i, ι (v i)) = (n : ℂ) • ∏ i, ι (v i) := by
  classical
  have h (t : Finset (Fin n)) : E (∏ i ∈ t, ι (v i)) = t.card • ∏ i ∈ t, ι (v i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ht =>
      rw [Finset.prod_insert hi, Derivation.leibniz,
        SymmetricAlgebraDerivation.extension_ι, LinearMap.id_apply, ht,
        Finset.card_insert_of_notMem hi]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
  simpa only [Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ] using h Finset.univ

private theorem inclusion_mem_homogeneous (n : ℕ) (z : Sym[ℂ]^n X.V) :
    SymmetricPowerAlgebra.inclusion n z ∈ (symmetricHomogeneousSubmodule X n).carrier := by
  apply (mem_symmetricHomogeneousSubmodule X n _).mpr
  have h : (E).toLinearMap.comp (SymmetricPowerAlgebra.inclusion n) =
      (n : ℂ) • SymmetricPowerAlgebra.inclusion n := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) X.V)
    intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply,
      SymmetricPowerAlgebra.inclusion_tprod]
    exact euler_prod_generators X n v
  exact LinearMap.congr_fun h z

/-- The canonical symmetric tensor map takes values in the homogeneous
coefficient of the original pair. -/
def symmetricPowerHomogeneousMap (n : ℕ) :
    Sym[ℂ]^n X.V →ₗ[ℂ] (symmetricHomogeneous X n).V := by
  letI := (symmetricAlgebra X).coaction
  exact (SymmetricPowerAlgebra.inclusion n).codRestrict
    (symmetricHomogeneousSubmodule X n).carrier.carrier (inclusion_mem_homogeneous X n)

@[simp] theorem symmetricPowerHomogeneousMap_tprod (n : ℕ) (v : Fin n → X.V) :
    (symmetricPowerHomogeneousMap X n (SymmetricPower.tprod ℂ v)).val = ∏ i, ι (v i) :=
  SymmetricPowerAlgebra.inclusion_tprod n v

theorem symmetricPowerHomogeneousMap_injective [FiniteDimensional ℂ X.V] (n : ℕ) :
    Function.Injective (symmetricPowerHomogeneousMap X n) := by
  intro z w h
  exact SymmetricPowerAlgebra.inclusion_injective n (congrArg Subtype.val h)

theorem symmetricPowerHomogeneousMap_surjective
    {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ X.V) (n : ℕ) :
    Function.Surjective (symmetricPowerHomogeneousMap X n) := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial b
  let F := e.toLinearMap.comp (SymmetricPowerAlgebra.inclusion (V := X.V) n)
  have him : homogeneousSubmodule I ℂ n ≤ LinearMap.range F := by
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨v, hv⟩ := SymmetricPowerAlgebra.exists_monomial_product n d hd
    refine ⟨SymmetricPower.tprod ℂ (fun i ↦ b (v i)), ?_⟩
    change e (SymmetricPowerAlgebra.inclusion n (SymmetricPower.tprod ℂ (fun i ↦ b (v i)))) = _
    rw [SymmetricPowerAlgebra.inclusion_tprod, map_prod]
    simpa only [e, SymmetricAlgebra.equivMvPolynomial_ι_apply, single_eq_monomial] using hv
  intro a
  have ha := (symmetricHomogeneousCoordinates X b n a).property
  obtain ⟨z, hz⟩ := him ha
  change e (SymmetricPowerAlgebra.inclusion n z) = e a.val at hz
  refine ⟨z, Subtype.ext (e.injective hz)⟩

/-- The literal symmetric tensor power is canonically the homogeneous
pair coefficient, with its defining products preserved. -/
def symmetricPowerHomogeneousEquiv [FiniteDimensional ℂ X.V] (n : ℕ) :
    Sym[ℂ]^n X.V ≃ₗ[ℂ] (symmetricHomogeneous X n).V :=
  LinearEquiv.ofBijective (symmetricPowerHomogeneousMap X n)
    ⟨symmetricPowerHomogeneousMap_injective X n,
      symmetricPowerHomogeneousMap_surjective X (Module.finBasis ℂ X.V) n⟩

end Representations
end ClassicalFPP
