import ClassicalFPP.OrdinaryLineLift

/-! The inducing character is determined on every compact component by a normalized section. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open SectionFour RationalComodule

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (Z : Representations.{0} L) (b : Z.V ≃ₗ[ℂ] ℂ)
  (χ : PairCharacter N.parabolicData.parabolicPair)
local notation "Q" => N.parabolicData.parabolic
local notation "Y" => (CategoryTheory.Functor.obj (N.parameterFunctor χ hP) Z)
local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "e" => (N.parameterEvaluation hP χ Z)
local notation "r₀" => N.parabolicData.compact.coordinate.toCoalgHom
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

theorem evaluate_compact_point (hχ : (χ.value : B) = 1)
    (p : B →ₐ[ℂ] ℂ) (k : R.K) (hk : R.point k = p.comp N.parabolicData.compact.coordinate.toAlgHom)
    (v : (Y).V) : (e) ((Y).compactAction k v) = atPoint p Z.coaction ((e) v) := by
  have hc : (W).coact ((e) v) = Z.coact ((e) v) :=
    congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦ d.coact ((e) v))
      (N.parameterFibre_coaction_eq χ Z hχ)
  have he : (W).coact ((e) v) = TensorProduct.map (e) (r) ((Y).coact v) :=
    LinearMap.congr_fun (N.parameterEvaluation_intertwinesRestriction hP χ Z).2 v
  rw [hc] at he
  rw [← Representations.action_coaction,R.action_apply,hk]
  change (e) (atPoint (p.comp N.parabolicData.compact.coordinate.toAlgHom) (Y).coaction v) =
    LinearMap.tensorComponent p.toLinearMap (Z.coact ((e) v))
  rw [he,LinearMap.tensorComponent_map]
  rfl

theorem fibre_compact_character (hχ : (χ.value : B) = 1)
    (p : B →ₐ[ℂ] ℂ) (k : R.K) (hk : R.point k = p.comp N.parabolicData.compact.coordinate.toAlgHom)
    (v : (Y).V) (hv : b ((e) v) = 1) (z : ℂ) (hz : (Y).compactAction k v = z • v)
    (w : Z.V) : b (atPoint p Z.coaction w) = z * b w := by
  have h₀ := N.evaluate_compact_point hP Z χ hχ p k hk v
  rw [hz,map_smul] at h₀
  have hw : w = b w • (e) v := by
    apply b.injective
    rw [map_smul,hv,smul_eq_mul,mul_one]
  conv_lhs => rw [hw]
  rw [map_smul,← h₀,map_smul,map_smul,hv,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

theorem evaluate_line_character (hχ : (χ.value : B) = 1)
    (p : B →ₐ[ℂ] ℂ) (k : R.K) (hk : R.point k = p.comp N.parabolicData.compact.coordinate.toAlgHom)
    (v : (Y).V) (hv : b ((e) v) = 1) (z : ℂ) (hz : (Y).compactAction k v = z • v)
    (w : (Y).V) : b ((e) ((Y).compactAction k w)) = z * b ((e) w) := by
  rw [N.evaluate_compact_point hP Z χ hχ p k hk w]
  exact N.fibre_compact_character hP Z b χ hχ p k hk v hv z hz _

end ClassicalFPP.OrdinaryInduction.NormalizedData
