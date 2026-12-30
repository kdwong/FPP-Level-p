import ClassicalFPP.SectionEightGradedInducedFamily
import ClassicalFPP.SectionEightSplitLine
import AlgebraicFPP.OrdinaryStabilizerFamily

/-! Construction of the normalized split family on the full stabilizer, for both forms of the group. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV OrdinaryGrading Langlands.LinearAlgebraicGroups Areas
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u₀" => rationalStabilizerRestriction P.adjoint H
local notation "L₀" => splitLevi P H
local notation "h₁" => C.real_splitElement hd hr
local notation "h₂" => C.splitElement_theta hd
local notation "N" => splitInduction P H K hP h₁ h₂
local notation "Q" => OrdinaryInduction.NormalizedData.parabolicData (N)
local notation "p₀" => (fun a : (B) →ₐ[ℂ] ℂ ↦ a)
local notation "A₁" => ℂ ⊗[ℝ] A
variable (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hη : ∀ D, C.determinantTrace t (P.inclusion D) =
    tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))
variable {μ : CompactType A} (hμ : μ.dim = 1)
  (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
  (hb : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    b (atPoint p μ.action v) = p (η : ℂ ⊗[ℝ] A) * b v)
variable {τ : CompactType A} (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    C.exteriorDirection hd ε (e (atPoint p τ.action v)) =
      p (η : ℂ ⊗[ℝ] A) • atPoint p P.adjoint (C.exteriorDirection hd ε (e v)))

include T hδ hA hK K hP hr hη hμ hb hs he in
theorem split_induced_family :
    ∃ (X : (I → ℝ) → HC.{0} R.pair) (F : ∀ x, CharacterCoefficient R (X x)),
      (∀ x k, (F x).character k = R.point k (η : A₁)) ∧
      (∀ x y, (F x).InducingEvaluation (stabilizerGroup P H R) (q)
        (fun Z ↦ splitExponent δ x (C.axial hd Z.val) +
          C.residualTrace hd t Z.val) (X y)) ∧
      ∃ U : ∀ x, (I → ℂ) ≃ₗ[ℂ] (R.action τ.action).IntertwiningMap (X x).obj.compactAction,
        ∀ x u w, (F x).value (U x u w) = areaDual δ u (e w) := by
  letI := splitLeviPresentation P H K hP h₁
  obtain ⟨γ,hγ,hα⟩ := C.split_line hd T hδ t hA hK K hP hr η hη
  let χ (y : I → ℝ) := C.splitCharacter hd (fun i ↦ (y i:ℂ)) (Q) p₀
    hA hK (parabolic P H K hP h₁ h₂) (stabilizer_separates P H)
    (point_stabilizes P H K hP h₁ h₂)
  have hχ (y : I → ℝ) : ((χ y).value : B) = 1 := rfl
  have hpt (p : (B) →ₐ[ℂ] ℂ) : R.point (stabilizerImage P H R p) =
      p.comp (Q).compact.coordinate.toAlgHom := by
    apply AlgHom.ext
    intro a
    exact (stabilizerImage_eval P H R p a).symm
  have hl (k : R.K) (hk : k ∈ stabilizerGroup P H R) :
      ∃ p, stabilizerImage P H R p = k := by
    obtain ⟨a,ha⟩ := (stabilizer_membership P H R k).mpr hk
    exact ⟨a.ofConv,ha⟩
  obtain ⟨X,F,hF,hF',_,U,hU⟩ := T.graded_induced_family (N) hd hδ
    (parabolic P H K hP h₁ h₂) (compact_inclusion P H K hP h₁ h₂)
    (stabilizer_separates P H) hA hK (point_stabilizes P H K hP h₁ h₂)
    γ η hγ hμ b hb ε hs e he (stabilizerImage P H R) (stabilizerImage_mem P H R)
    hpt hl χ hχ
  refine ⟨X,F,hF,?_,U,hU⟩
  intro y w
  have ha : (N).lineExponent γ.line γ.coordinate (χ y) =
      fun Z ↦ splitExponent δ y (C.axial hd Z.val) + C.residualTrace hd t Z.val :=
    funext (hα y)
  have h := hF' y w
  rw [ha] at h
  exact h

end ClassicalFPP.SectionEight.StarCoordinates
