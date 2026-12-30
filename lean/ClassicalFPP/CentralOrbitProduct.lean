import SharedGK.Modules.Basic
import ClassicalFPP.CentralShiftPolynomial

/-! A central element cutting out the Weyl translates of an affine hyperplane. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PositiveCartan
attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "R" => C.rootSystem
local notation "W" => C.rootSystem.weylGroup
local notation "E" w:arg => RootPairing.Equiv.weightEquiv C.rootSystem C.rootSystem (Subtype.val (w : W))

open private ClassicalFPP.abelianEnvelopingCommRing from ClassicalFPP.CentralShiftPolynomial

/-- The zero locus of the central element is the union of the Weyl
translates of the hyperplane $\nu(X)=a$ in normalized coordinates. -/
theorem exists_central_orbit_product (X : C.h) (a : ℂ) :
    ∃ z : C.Center, ∀ ν : Module.Dual ℂ C.h,
      C.centralCharacter ν z = 0 ↔ ∃ w : W, (E w) ν X = a := by
  classical
  letI : Finite (W) := RootPairing.finite_weylGroup (R)
  letI : Fintype (W) := Fintype.ofFinite _
  letI := ClassicalFPP.abelianEnvelopingCommRing (H := C.h)
  have hp₀ := (existsUnique_opposite_harishChandra_projection_positive
    C.h C.positiveElement C.regular).exists.choose_spec
  obtain ⟨T,σ,hT,hσ,hp,_⟩ := opposite_harishChandra_surjective
    C.h C.positiveElement C.regular C.oppositeProjection hp₀
  let p := T.toAlgHom.comp C.oppositeProjection
  let b := ι ℂ X - algebraMap ℂ (U C.h) a
  let q := ∏ w : W, σ w b
  have hq : q ∈ p.range := by
    unfold p
    rw [hp,Algebra.mem_iInf]
    intro v
    change σ v (∏ w : W, σ w b) = ∏ w : W, σ w b
    rw [map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft v)
    intro w
    change σ v (σ w b) = σ (v*w) b
    rw [map_mul]
    rfl
  obtain ⟨z,hz⟩ := hq
  refine ⟨z,fun ν ↦ ?_⟩
  have he : (cartanEnvelopingEvaluation ν).comp p = C.centralCharacter ν := by
    unfold p centralCharacter
    rw [← AlgHom.comp_assoc]
    congr 1
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro Y
    simp only [LieHom.comp_apply,AlgHom.toLieHom_apply,AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom,lift_ι_apply]
    change cartanEnvelopingEvaluation ν (T (ι ℂ Y)) = (ν + C.rho) Y
    rw [hT,map_add,AlgHom.commutes,cartanEnvelopingEvaluation_ι]
    rfl
  have hv (w : W) :
      cartanEnvelopingEvaluation ν (σ w b) = (E (w⁻¹)) ν X - a := by
    unfold b
    rw [map_sub,AlgEquiv.commutes,hσ,map_sub,cartanEnvelopingEvaluation_ι,
      AlgHom.commutes,Algebra.algebraMap_self_apply]
    exact congrArg (· - a) (DFunLike.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply
      (R) (R) X (w⁻¹ : W).1.toHom) ν).symm
  change p z = q at hz
  rw [← he,AlgHom.comp_apply,hz]
  unfold q
  simp only [map_prod,hv,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w⁻¹,hw⟩
  rintro ⟨w,hw⟩
  exact ⟨w⁻¹,by rw [inv_inv,hw]⟩

end ClassicalFPP.PositiveCartan
