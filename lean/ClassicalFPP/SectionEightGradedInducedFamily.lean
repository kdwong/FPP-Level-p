import ClassicalFPP.SectionEightGradedExteriorCopies
import AlgebraicFPP.TwoTypesFamily
import ClassicalFPP.ComplexPointHom

/-! The character and exterior-square part of normalized parabolic induction as an algebraic family. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  {C : StarCoordinates D n} {z : Fin n → ℝ} (T : DiagonalChamber C z)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (hd : n = 2*r + δ) (hδ : δ ≤ 1)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)
  (hk : ∀ Y : P.k, ⁅C.splitElement hd,Y.val⁆ = 0 →
    Y.val ∈ N.parabolicData.ambientPair.inclusion.range)
  (hB : AlgebraicPointsSeparate B) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hfix : ∀ p : B →ₐ[ℂ] ℂ, atPoint (p.comp N.parabolicData.compact.coordinate.toAlgHom)
    P.adjoint (C.splitElement hd) = C.splitElement hd)
  (γ : PairCharacter L) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hγ : (γ.value : B) = N.parabolicData.compact.coordinate (η : ℂ ⊗[ℝ] A))
open CartanPair WithConv
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "ν" => N.parabolicData.compact.coordinate
local notation "κ₀" => MonoidHom.id (WithConv (B →ₐ[ℂ] ℂ))
local notation "S" a:arg => CategoryTheory.Functor.obj (N.parameterFunctor a P.preservesBracket) γ.line
local notation "ev" a:arg => N.parameterEvaluation P.preservesBracket a γ.line

variable {μ : CompactType A} (hμ : μ.dim = 1)
  (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
  (hb : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    b (atPoint p μ.action v) = p (η : ℂ ⊗[ℝ] A) * b v)
variable {τ : CompactType A} (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] alternating (Index r δ))
  (he : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    C.exteriorDirection hd ε (e (atPoint p τ.action v)) =
      p (η : ℂ ⊗[ℝ] A) • atPoint p P.adjoint (C.exteriorDirection hd ε (e v)))

include T hδ hp hk hB hA hK hfix hγ hμ hb hs he in
theorem graded_induced_family {M : Subgroup R.K}
    (m : (B →ₐ[ℂ] ℂ) → R.K) (hm : ∀ p, m p ∈ M)
    (hr : ∀ p, R.point (m p) = p.comp (ν).toAlgHom)
    (honto : ∀ k ∈ M, ∃ p, m p = k) {Ω : Type}
    (χ : Ω → PairCharacter N.parabolicData.parabolicPair)
    (hχ : ∀ x, ((χ x).value : B) = 1) :
    ∃ (X : Ω → HC.{0} R.pair) (F : ∀ x, CharacterCoefficient R (X x)),
      (∀ x k, (F x).character k = R.point k (η : A₁)) ∧
      (∀ x y, (F x).InducingEvaluation M N.parabolicData.parabolic
        (N.lineExponent γ.line γ.coordinate (χ x)) (X y)) ∧
      (∀ x, ∃ i : (X x).obj ⟶ S (χ x), Function.Injective (GK.linear i)) ∧
      ∃ U : ∀ x, (Fin r → ℂ) ≃ₗ[ℂ] (R.action τ.action).IntertwiningMap (X x).obj.compactAction,
        ∀ x u w, (F x).value (U x u w) = areaDual δ u (e w) := by
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [hp,show P.inclusion.range = P.k from P.range_eq_fixed]
    exact T.split_spans hd hδ
  let ψ : R.K →* ℂ :=
    (Units.coeHom ℂ).comp ((evaluateGroupLike η).comp R.pointsEquiv.toMonoidHom)
  have hz (k : R.K) : R.action μ.action k (b.symm 1) = ψ k • b.symm 1 := by
    apply b.injective
    rw [R.action_apply,hb,map_smul,smul_eq_mul]
    rfl
  haveI : Module.Finite ℂ γ.line.V := Module.Finite.of_surjective γ.coordinate.symm.toLinearMap
    γ.coordinate.symm.surjective
  obtain ⟨X,F,hF,hF',hi,U,hU⟩ := twoTypes_family N P.preservesBracket γ.line γ.coordinate
    μ.action τ.action (fun p ↦ p) hB m hm hr honto hspan (b.symm 1) ψ hz
    (fun y w ↦ areaDual δ y (e w)) χ hχ
    (fun x ↦ T.line_copy N hd hδ hp hk hB hA γ η hγ hμ b hb (χ x) (hχ x))
    (fun x ↦ T.exterior_copies N hd hδ hp hk hB hA hK hfix γ η hγ ε hs e he (χ x) (hχ x))
  exact ⟨X,F,fun x k ↦ by rw [hF]; rfl,hF',hi,U,hU⟩

end ClassicalFPP.SectionEight.DiagonalChamber
