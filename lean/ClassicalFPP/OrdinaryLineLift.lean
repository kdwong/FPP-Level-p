import ClassicalFPP.OrdinaryLineEvaluation
import ClassicalFPP.OrdinaryCompactReciprocity

/-! A scalar functional on a pair module defines an ordinary intertwiner. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open SectionFour
universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (Z : Representations.{u} L) (b : Z.V ≃ₗ[ℂ] ℂ)
local notation "Q" => N.parabolicData.parabolic
open Langlands.HarishChandra RationalComodule
variable (χ : PairCharacter N.parabolicData.parabolicPair)
local notation "M" => (CategoryTheory.Functor.obj (N.parameterFunctor χ hP) Z)
local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "e" => (N.parameterEvaluation hP χ Z)
local notation "r₀" => N.parabolicData.compact.coordinate.toCoalgHom
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

/-- The entire infinitesimal scalar of the inducing line. -/
def lineExponent (Y : Q) : ℂ := N.fixedExponent Z b Y + χ.differential Y

theorem fibre_line (Y : Q) (v : Z.V) :
    b ((W).action Y v) = N.lineExponent Z b χ Y * b v := by
  have hz : b (Z.action (N.parabolicData.projection Y) v) =
      b (Z.action (N.parabolicData.projection Y) (b.symm 1)) * b v := by
    have hw : v = b v • b.symm 1 := by
      apply b.injective
      rw [map_smul,b.apply_symm_apply,smul_eq_mul,mul_one]
    conv => lhs; rw [hw]
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  rw [N.parameterFibre_action,map_add,hz,map_smul,smul_eq_mul,lineExponent,
    fixedExponent,add_assoc,← add_mul]

variable {ι : Type*} (p : ι → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
  (hχ : (χ.value : B) = 1)
  (X : Representations.{u} P) (φ : Module.Dual ℂ X.V)
  (ha : ∀ (Y : (N.parabolicData.parabolic)) v, φ (X.action Y.val v) = N.lineExponent Z b χ Y * φ v)
  (hk : ∀ i v, φ (atPoint ((p i).comp N.parabolicData.compact.coordinate.toAlgHom)
    X.coaction v) = b (atPoint (p i) Z.coaction (b.symm (φ v))))

include hp hχ ha hk in
theorem line_restriction :
    Representations.IntertwinesRestriction (Q).incl (r) X (W)
      (b.symm.toLinearMap.comp φ) := by
  constructor
  · intro Y v
    apply b.injective
    change b (b.symm (φ (X.action Y.val v))) = b ((W).action Y (b.symm (φ v)))
    rw [N.fibre_line,b.apply_symm_apply,b.apply_symm_apply,ha]
  apply LinearMap.ext
  intro v
  apply tensor_eq_of_separatingPoints p hp
  intro i
  let f := b.symm.toLinearMap.comp φ
  have he : (W).coact (f v) = Z.coact (f v) :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact (f v))
      (N.parameterFibre_coaction_eq χ Z hχ)
  change LinearMap.tensorComponent (p i).toLinearMap ((W).coact (f v)) =
    LinearMap.tensorComponent (p i).toLinearMap (TensorProduct.map f (r) (X.coact v))
  rw [he,LinearMap.tensorComponent_map]
  apply b.injective
  change b (atPoint (p i) Z.coaction (b.symm (φ v))) =
    b (b.symm (φ (atPoint ((p i).comp N.parabolicData.compact.coordinate.toAlgHom)
      X.coaction v)))
  rw [b.apply_symm_apply,hk]

include hp hχ ha hk in
/-- Frobenius reciprocity with scalar evaluation at the identity. -/
theorem lift_line : ∃ f : X ⟶ (M), ∀ v, b ((e) (GK.linear f v)) = φ v := by
  obtain ⟨F,⟨hF,he⟩,_⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z X _
    (N.line_restriction Z b χ p hp hχ X φ ha hk)
  refine ⟨Representations.ofMap F hF,fun v ↦ ?_⟩
  have hv : (e) (F v) = b.symm (φ v) := LinearMap.congr_fun he v
  exact (congrArg b hv).trans (b.apply_symm_apply (φ v))

end ClassicalFPP.OrdinaryInduction.NormalizedData
