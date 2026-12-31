import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularPaired
import AlgebraicFPP.PlaneSpinWeight
import ClassicalFPP.BlockTangentComplement

/-! The defining action generates the coordinates of the paired subgroup. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule WithConv CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFour TauCeti.Comodule TauCeti.GeneralLinear
variable {A V : Type} [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ A V] {k : ℕ} (b : Basis (Fin k) ℂ V)
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ A
local notation "π" => coordinateBialgHom (H := A) b

theorem tangent_eq_iff {B W : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W] (e : Basis (Fin k) ℂ W)
    (D : 𝔞) (E : AlgebraicGroupLieAlgebra ℂ B) :
    coordinateTangentMap (π) D = coordinateTangentMap (coordinateBialgHom (H := B) e) E ↔
      LinearMap.toMatrix b b (lieAction V D) = LinearMap.toMatrix e e (lieAction W E) := by
  let f := coordinateBialgHom (H := B) e
  constructor
  · intro h
    have hh := congrArg (tangentFunctional _) h
    rw [coordinateTangentMap_functional,coordinateTangentMap_functional] at hh
    ext i j
    rw [toMatrix_lieAction,toMatrix_lieAction]
    have he := LinearMap.congr_fun hh (genericMatrix ℂ k i j)
    change tangentFunctional A D ((π) (genericMatrix ℂ k i j)) =
      tangentFunctional B E (coordinateBialgHom (H := B) e (genericMatrix ℂ k i j)) at he
    rwa [genericMatrix_apply,coordinateBialgHom_X,coordinateBialgHom_X] at he
  · intro h
    have he : (tangentDualNumberPoint D).comp (π).toAlgHom =
        (tangentDualNumberPoint E).comp f.toAlgHom := by
      apply coordinateHopfAlgebra_algHom_ext ℂ k
      intro i j
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      unfold f
      erw [coordinateBialgHom_X,coordinateBialgHom_X]
      apply TrivSqZeroExt.ext
      · exact (counit_coefficientMatrix b i j).trans (counit_coefficientMatrix e i j).symm
      · change tangentFunctional A D (coefficientMatrix (C := A) b i j) =
          tangentFunctional B E (coefficientMatrix (C := B) e i j)
        rw [← toMatrix_lieAction,← toMatrix_lieAction,h]
    apply tangentFunctional_injective
    rw [coordinateTangentMap_functional,coordinateTangentMap_functional]
    exact LinearMap.ext fun x ↦ congrArg TrivSqZeroExt.snd (AlgHom.congr_fun he x)

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "T" => DiagonalLaurentCoordinate I

theorem weight_in_range (r : A →ₐc[ℂ] (T))
    (m : I → ℤ) (v : V) (hv : v ≠ 0)
    (h : ∀ i, lieAction V (coordinateTangentMap r (diagonalLaurentTangent i)) v = (m i:ℂ) • v) :
    ∃ a, r ((π) a) = diagonalLaurentMonomial m := by
  let c := (inferInstance : TauCeti.Comodule ℂ A V)
  let d := corestrictRationalComodule r.toCoalgHom c
  have e : d.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial m := by
    apply diagonalLaurent_coact_of_eigen
    intro i
    rw [←diagonalLaurentTangent_functional]
    refine (corestrict_coactComponent r.toCoalgHom c (tangentFunctional (T) (diagonalLaurentTangent i)) v).trans ?_
    have h' := h i
    change LinearMap.tensorComponent (tangentFunctional A _) (c.coact v) = _ at h'
    rw [coordinateTangentMap_functional] at h'
    exact h'
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  obtain ⟨a,ha⟩ := matrixCoefficientSubalgebra_le_coordinateBialgHom_range (H := A) b
    (matrixCoefficient_mem_subalgebra (C := A) f v)
  refine ⟨a, ?_⟩
  change (π) a = matrixCoefficient (C := A) f v at ha
  rw [ha,matrixCoefficient_def]
  have E : ∀ z : V ⊗[ℂ] A, r (TensorProduct.lid ℂ A (f.rTensor A z)) =
      TensorProduct.lid ℂ (T) (f.rTensor (T)
        (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | tmul a u =>
      rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,map_smul,TensorProduct.map_tmul,
        LinearMap.rTensor_tmul,TensorProduct.lid_tmul]
      rfl
  refine (E (c.coact v)).trans ?_
  change TensorProduct.lid ℂ (T) (f.rTensor (T) (d.coact v)) = _
  rw [e,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,hf,one_smul]

#print axioms weight_in_range
#print axioms tangent_eq_iff
end ClassicalFPP.ABPTV.InvariantDifferentials
