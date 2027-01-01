import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedRotation
import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.RationalTangentJordan
import ClassicalFPP.CoordinateTangentConjugation

/-! Real parameters of compact algebraic tori and their conjugate inverse. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
open SectionSeven SectionFour

variable {A V : Type} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (f : A →ₐc[ℂ] DiagonalLaurentCoordinate (Fin n))

local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
local notation "D" => fun i ↦ coordinateTangentMap f (diagonalLaurentTangent i)

def compactEvaluation : (Fin n → ℂˣ) →* WithConv (A →ₐ[ℂ] ℂ) :=
  (pointPullback (F := ℂ) f).comp (diagonalLaurentPointHom n)

variable (c : TauCeti.Comodule ℂ A V)
local notation "U" => corestrictRationalComodule f.toCoalgHom c

theorem torus_derivative (x : V) (i : Fin n) :
    LinearMap.tensorComponent (diagonalLaurentExponent i) ((U).coact x) =
      (letI := c; lieAction V ((D) i) x) := by
  change LinearMap.tensorComponent (diagonalLaurentExponent i)
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (c.coact x)) =
    LinearMap.tensorComponent (tangentFunctional A ((D) i)) (c.coact x)
  rw [coordinateTangentMap_functional,diagonalLaurentTangent_functional,
    LinearMap.tensorComponent_map,LinearMap.id_apply]

theorem torus_eigenvector (x : V) (m : Fin n → ℤ)
    (h : letI := c; ∀ i, lieAction V ((D) i) x = (m i : ℂ) • x) :
    (U).coact x = x ⊗ₜ[ℂ] diagonalLaurentMonomial m := by
  apply diagonalLaurent_coact_of_eigen
  intro i
  rw [torus_derivative]
  exact h i

theorem compactEvaluation_on_weight (z : Fin n → ℂˣ) (x : V) (m : Fin n → ℤ)
    (h : letI := c; ∀ i, lieAction V ((D) i) x = (m i : ℂ) • x) :
    pointRepresentation c (compactEvaluation f z) x = (∏ i, ((z i ^ m i : ℂˣ) : ℂ)) • x := by
  have he := congrArg (LinearMap.tensorComponent (diagonalLaurentEvaluation n z).toLinearMap)
    (torus_eigenvector f c x m h)
  rw [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,diagonalLaurentEvaluation_monomial] at he
  change LinearMap.tensorComponent _
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (c.coact x)) = _ at he
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply] at he
  exact he

local notation "a₀" => (inferInstance : TauCeti.Comodule ℂ A A)
theorem regular_character_value (z : Fin n → ℂˣ) (x : A) (m : Fin n → ℤ)
    (h : ∀ i, ((D) i).val x = (m i : ℂ) • x) :
    (compactEvaluation f z).ofConv x =
    (∏ i, ((z i ^ m i : ℂˣ) : ℂ)) * Coalgebra.counit (R := ℂ) x := by
  have he := compactEvaluation_on_weight f (a₀) z x m (by
    intro i
    rw [regular_lieAction_eq_derivation]
    exact h i)
  have hε (p : G) : Coalgebra.counit (R := ℂ) (pointRepresentation (a₀) p x) = p.ofConv x := by
    have hy (t : A ⊗[ℂ] A) : Coalgebra.counit (R := ℂ)
        (LinearMap.tensorComponent p.ofConv.toLinearMap t) =
        p.ofConv ((TensorProduct.lid ℂ A) ((Coalgebra.counit (R := ℂ)).rTensor _ t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul a b => simp [mul_comm]
    exact (hy (Coalgebra.comul x)).trans (by rw [Coalgebra.rTensor_counit_comul,
      TensorProduct.lid_tmul,one_smul])
  rw [← hε,he,map_smul,smul_eq_mul]

/-- In the compact real form the conjugate of a real argument of the
complex torus is its inverse. This holds on the entire covering group. -/
theorem compactEvaluation_real (γ : CoordinateConjugation A)
    (hi : ∀ i, γ.tangent ((D) i) = -((D) i)) (z : Fin n → ℂˣ)
    (hz : ∀ i, conj ((z i : ℂˣ) : ℂ) = ((z i : ℂˣ) : ℂ)) :
    γ.point (compactEvaluation f z) = (compactEvaluation f z)⁻¹ := by
  rw [← map_inv]
  let p := γ.point (compactEvaluation f z)
  let q := compactEvaluation f z⁻¹
  suffices hh : p.ofConv.toLinearMap - q.ofConv.toLinearMap = 0 from
    ofConv_injective (AlgHom.ext fun x ↦ LinearMap.congr_fun (sub_eq_zero.mp hh) x)
  by_contra hn
  obtain ⟨m,x,hx,he⟩ := diagonalLaurent_detects_weight
    (corestrictRationalComodule f.toCoalgHom (a₀)) _ hn
  have ht (i) : ((D) i).val x = (m i : ℂ) • x := by
    have hw := torus_derivative f (a₀) x i
    rw [he,LinearMap.tensorComponent_tmul,diagonalLaurentExponent_monomial,
      regular_lieAction_eq_derivation] at hw
    exact hw.symm
  have hc (i) : ((D) i).val (γ.equiv x) = ((-m) i : ℂ) • γ.equiv x := by
    have ha := congrArg (fun d : AlgebraicGroupLieAlgebra ℂ A ↦ d.val (γ.equiv x)) (hi i)
    change γ.equiv (((D) i).val (γ.equiv (γ.equiv x))) = -((D) i).val (γ.equiv x) at ha
    rw [γ.involutive,ht,γ.equiv.map_smulₛₗ] at ha
    simpa using congrArg Neg.neg ha.symm
  apply hx
  rw [LinearMap.sub_apply,sub_eq_zero]
  change conj ((compactEvaluation f z).ofConv (γ.equiv x)) =
    (compactEvaluation f z⁻¹).ofConv x
  rw [regular_character_value f z _ (-m) hc, regular_character_value f _ _ m ht,
    γ.counit, map_mul,Complex.conj_conj, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply,Pi.inv_apply,inv_zpow']
  simp [map_zpow₀,hz]

#print axioms compactEvaluation_real
#print axioms compactEvaluation_on_weight
#print axioms regular_character_value
end ClassicalFPP.SectionSix
