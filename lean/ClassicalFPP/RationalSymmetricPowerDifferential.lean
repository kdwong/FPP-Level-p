import ClassicalFPP.RationalSymmetricPower
import ClassicalFPP.SymmetricAlgebraDerivation

/-! The differentiated rational action on pure symmetric tensors. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ B V)

local notation "S" => SymmetricAlgebra ℂ V
local notation "ι" => SymmetricAlgebra.ι ℂ V

/-- The differential of the symmetric-algebra action is the derivation
extending the differential on the defining space. -/
theorem symmetricAlgebra_differential (D : AlgebraicGroupLieAlgebra ℂ B) (a : S) :
    letI := d
    let T := coactComponent (M := V) (tangentFunctional B D)
    letI := SymmetricAlgebraCoaction.comodule d
    coactComponent (tangentFunctional B D) a = SymmetricAlgebraDerivation.extension T a := by
  letI := d
  let T := coactComponent (M := V) (tangentFunctional B D)
  letI := SymmetricAlgebraCoaction.comodule d
  let F := SymmetricAlgebraCoaction.algebraMap d
  let E := SymmetricAlgebraDerivation.extension T
  have hm (a b : S) :
      LinearMap.tensorComponent (tangentFunctional B D) (F (a * b)) =
        a * LinearMap.tensorComponent (tangentFunctional B D) (F b) +
        b * LinearMap.tensorComponent (tangentFunctional B D) (F a) := by
    rw [map_mul, tangent_component_mul]
    change _ * LinearMap.tensorComponent Coalgebra.counit (coact (C := B) b) +
      LinearMap.tensorComponent Coalgebra.counit (coact (C := B) a) * _ = _
    rw [counit_component, counit_component]
    ring
  change LinearMap.tensorComponent (tangentFunctional B D) (F a) = E a
  induction a using SymmetricAlgebra.induction with
  | algebraMap c =>
    have hz : tangentFunctional B D (1 : B) = 0 := by
      change Coalgebra.counit (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    rw [Derivation.map_algebraMap, F.commutes]
    change LinearMap.tensorComponent (tangentFunctional B D)
      ((algebraMap ℂ S c) ⊗ₜ[ℂ] (1 : B)) = 0
    rw [LinearMap.tensorComponent_tmul, hz, zero_smul]
  | «ι» v =>
    change _ = SymmetricAlgebraDerivation.extension T (ι v)
    rw [SymmetricAlgebraDerivation.extension_ι, SymmetricAlgebraCoaction.algebraMap_ι,
      LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => rw [hm, Derivation.leibniz, ha, hb]; rfl

variable (hB : AlgebraicPointsSeparate B) [FiniteDimensional ℂ V]

/-- If a tangent element acts on a vector with eigenvalue c, its action
on the n-th pure symmetric tensor has eigenvalue n c. -/
theorem symmetricPower_differential_pure (n : ℕ) (D : AlgebraicGroupLieAlgebra ℂ B)
    (v : V) (c : ℂ)
    (hv : letI := d; coactComponent (tangentFunctional B D) v = c • v) :
    letI := symmetricPowerComodule d hB n
    coactComponent (tangentFunctional B D) (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v)) =
      ((n : ℂ) * c) • SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v) := by
  letI := d
  let T := coactComponent (M := V) (tangentFunctional B D)
  have hpow (k : ℕ) : SymmetricAlgebraDerivation.extension T ((ι v) ^ k) =
      ((k : ℂ) * c) • (ι v) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, ih, SymmetricAlgebraDerivation.extension_ι, hv, map_smul]
      change (ι v) ^ k * (c • ι v) + ι v * (((k : ℂ) * c) • (ι v) ^ k) = _
      rw [mul_smul_comm, mul_smul_comm, mul_comm (ι v) ((ι v) ^ k), ← add_smul]
      congr 1
      push_cast
      ring
  letI := symmetricPowerComodule d hB n
  letI := SymmetricAlgebraCoaction.comodule d
  let f : Hom ℂ B (Sym[ℂ]^n V) S :=
    ⟨SymmetricPowerAlgebra.inclusion n, symmetricPowerComodule_inclusion d hB n⟩
  apply SymmetricPowerAlgebra.inclusion_injective n
  change f (coactComponent (tangentFunctional B D)
    (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v))) = _
  rw [← differential_natural D f, map_smul]
  change coactComponent (tangentFunctional B D)
    (SymmetricPowerAlgebra.inclusion n (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v))) =
      ((n : ℂ) * c) • SymmetricPowerAlgebra.inclusion n (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v))
  rw [SymmetricPowerAlgebra.inclusion_tprod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [symmetricAlgebra_differential]
  exact hpow n

end ClassicalFPP.RationalComodule
