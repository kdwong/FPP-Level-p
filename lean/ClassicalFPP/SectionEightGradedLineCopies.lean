import ClassicalFPP.SectionEightGradedReciprocity
import ClassicalFPP.PairCharacterLine
import ClassicalFPP.PairCoordinateTransport

/-! Normalized copies of the compact character in the split parabolic series. -/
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

include hB in
theorem all_points_separate : SeparatingPointFamily (fun k ↦ ((κ₀) k).ofConv) :=
  fun a b h ↦ hB a b (fun p ↦ h (toConv p))

theorem restricted_type {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (A₁) V) (k : WithConv (B →ₐ[ℂ] ℂ)) (v : V) :
    inducingRestriction N (κ₀) c k v = atPoint (k.ofConv.comp (ν).toAlgHom) c v :=
  SectionFour.pairCoordinate_corestrict_atPoint (ν) c k.ofConv v

variable {μ : CompactType A} (hμ : μ.dim = 1)
  (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
  (hb : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    b (atPoint p μ.action v) = p (η : ℂ ⊗[ℝ] A) * b v)

include T hδ hp hk hB hA hγ hμ hb in
theorem line_copy (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1) :
    letI := μ.action
    letI := (S χ).coaction
    ∃ j : TauCeti.Comodule.Hom ℂ (A₁) (Fin μ.dim → ℂ) (S χ).V,
      γ.coordinate ((ev χ) (j (b.symm 1))) = 1 := by
  letI := μ.action
  letI := (S χ).coaction
  have hV : Module.finrank ℂ (Fin μ.dim → ℂ) = 1 := by simpa using hμ
  let f := b.trans γ.coordinate.symm
  have hf (k : WithConv (B →ₐ[ℂ] ℂ)) (v : Fin μ.dim → ℂ) :
      f (inducingRestriction N (κ₀) μ.action k v) = pointRepresentation γ.line.coaction k (f v) := by
    apply γ.coordinate.injective
    have he (w) : γ.coordinate (f w) = b w := γ.coordinate.apply_symm_apply _
    rw [he,restricted_type,hb]
    change _ = γ.coordinate (atPoint k.ofConv γ.line.coaction (f v))
    rw [γ.line_atPoint,hγ,he]
    rfl
  obtain ⟨_,j,hj⟩ := T.character_evaluation N χ γ.line hd hp hk (κ₀)
    (all_points_separate hB) hA hχ μ.action hδ hV f hf
  refine ⟨j,?_⟩
  rw [hj]
  exact (γ.coordinate.apply_symm_apply _).trans (b.apply_symm_apply 1)

end ClassicalFPP.SectionEight.DiagonalChamber
