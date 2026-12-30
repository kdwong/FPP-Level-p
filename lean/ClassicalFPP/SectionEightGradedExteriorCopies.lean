import ClassicalFPP.SectionEightGradedLineCopies
import ClassicalFPP.ComplexPointHom

/-! Area coordinates for the exterior multiplicity space of the split parabolic series. -/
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

variable {τ : CompactType A} (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] alternating (Index r δ))
  (he : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    C.exteriorDirection hd ε (e (atPoint p τ.action v)) =
      p (η : ℂ ⊗[ℝ] A) • atPoint p P.adjoint (C.exteriorDirection hd ε (e v)))

include T hδ hp hk hB hA hK hfix hγ hs he in
theorem exterior_copies (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1) :
    letI := τ.action
    letI := (S χ).coaction
    ∃ f : (Fin r → ℂ) ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ (A₁) (Fin τ.dim → ℂ) (S χ).V,
      ∀ y v, γ.coordinate ((ev χ) (f y v)) = areaDual δ y (e v) := by
  let ψ (k : WithConv (B →ₐ[ℂ] ℂ)) := k.ofConv (γ.value : B)
  have hψ (k : WithConv (B →ₐ[ℂ] ℂ)) : ψ k ≠ 0 :=
    (evaluateGroupLike γ.value k).ne_zero
  refine T.exterior_evaluation N χ γ.line hd hp hk (κ₀) (all_points_separate hB)
    hA hK (fun k ↦ hfix k.ofConv) hχ τ.action hδ ε hs ψ hψ e γ.coordinate ?_
    (fun k w ↦ γ.line_atPoint k.ofConv w)
  intro k v
  rw [restricted_type,he]
  dsimp only [ψ]
  rw [hγ]
  rfl

end ClassicalFPP.SectionEight.DiagonalChamber
