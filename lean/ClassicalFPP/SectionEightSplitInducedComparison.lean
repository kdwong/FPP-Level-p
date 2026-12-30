import ClassicalFPP.SectionEightSplitInducedFamily
import ClassicalFPP.SectionEightCharacterPlaneComparison
import ClassicalFPP.SectionEightSplitCharacterEigen
import AlgebraicFPP.CharacterCyclicIdentification
import AlgebraicFPP.CompactLineOccurrence
import AlgebraicFPP.JointNormalization
import AlgebraicFPP.HCRealPointHermitianPairForm

/-! Comparison on the prescribed simple module with the infinitesimal character of split induction. -/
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
variable (a : ℝ) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hη : ∀ D, C.determinantTrace (a:ℂ) (P.inclusion D) =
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
theorem split_induced_comparison (ht : |a| ≤ 1/2) (hε : ε*a = -|a|)
    {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ i, 0 ≤ ξ i)
    (hc : CentralModuloCharacter P.pairCoordinates.inclusion
      (fun D ↦ tangentFunctional (A₁) D (η:A₁)))
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (𝔤)) →ₐ[ℂ] ℂ}
    (hχ : ∀ (Y : HC.{0} R.pair) (G : CharacterCoefficient R Y),
      G.InducingEvaluation (stabilizerGroup P H R) (q)
        (fun Z ↦ splitExponent δ ξ (C.axial hd Z.val) +
          C.residualTrace hd (a:ℂ) Z.val) Y → HasInfinitesimalCharacter Y.obj.lieAction χ)
    {J : HC.{0} R.pair} (hJ : Simple J) (hχJ : HasInfinitesimalCharacter J.obj.lieAction χ)
    (hj : J.obj.toJointRepresentation.ContainsType (R.action μ.action))
    (hHJ : ∃ B₀, HermitianOn R J B₀) :
    Nonempty (PlaneComparison R (P.pairCoordinatesConjugation hP) J μ τ ξ δ a ε) := by
  obtain ⟨X,F,hF,hF',U,hU⟩ :=
    C.split_induced_family hd T hδ (a:ℂ) hA hK K hP hr η hη hμ b hb ε hs e he
  have hψ (x y) : (F x).character = (F y).character :=
    MonoidHom.ext fun k ↦ (hF x k).trans (hF y k).symm
  have hb' (k : R.K) (v : Fin μ.dim → ℂ) :
      b (R.action μ.action k v) = R.point k (η : A₁) * b v := by
    rw [R.action_apply,hb]
  obtain ⟨v,hv,hv'⟩ := eigenvector_of_contains μ.action b η hb' (inCoordinates R J) hj
  obtain ⟨π,_,hπ⟩ := character_cyclic_identification μ.action b η hb' K.linearlyReductive hc
    (F ξ) (hF' ξ ξ).separates (hF ξ) (hχ _ _ (hF' ξ ξ)) J hJ hχJ v hv hv'
  obtain ⟨B₀,hB₀⟩ := hHJ
  have hsep : SeparatingPointFamily (fun p : A →ₐ[ℝ] ℝ ↦ complexPoint A p) :=
    fun u v hh ↦ K.separating u v fun k ↦ hh (K.point k).ofConv
  let B₁ := (coordinateForm R J B₀ hB₀).toPairForm J hP hsep
  have hdif (x) := C.split_character_eigen (a:ℂ) (F x) η hη (hF x)
  refine C.character_plane_comparison hd hA hK K hP hr a X F hψ hF' ε hs e ?_ U hU hdif
    T hδ ht hε hξ hn η hη (fun k ↦ (hF ξ k).symm) hμ b ?_ π B₁ hJ hB₀.2.2 hπ
  · intro x k w
    rw [R.action_apply,he,hF]
    exact congrArg (fun u ↦ R.point k (η : A₁) • u) (LinearMap.congr_fun (R.adjoint k) _)
  intro k w
  rw [hb',hF]

end ClassicalFPP.SectionEight.StarCoordinates
