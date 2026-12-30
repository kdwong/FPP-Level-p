import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalLevelWeight
import AlgebraicFPP.OrthogonalLevelParameter
import AlgebraicFPP.OrthogonalFibreSymmetry
import AlgebraicFPP.PositivePlaneFrame
import AlgebraicFPP.RestoredPositiveSymmetry
import AlgebraicFPP.Symplectic.SelectedParameter

/-! Opposite pairs of deviations at every positive orthogonal content. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)


open PositivePlane
local notation "Ix" => Fin a ⊕ Fin b
variable {α : Weight a} {β : Weight b} {t : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "C₂" => fullPlaneContent α β ε δ t

variable {X : HC.{0} ρP.pair}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "Z₀" => C.selectedAtFineParameter I h23
local notation "ψ₀" => C.fineParameter I h23
local notation "m₀" => levelCentre α β ε δ t

theorem signature_content_fibre
  (hα : Antitone α) (hβ : Antitone β)
  (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
  (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
  (hg : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i)
  (x : ℝ) (hx : 0 < x)
    (n : ℕ) [Nonempty (Fin n)] (f : Fin n ≃ {i // (C₀) i = x}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      (e₁).repr (Z₀).parameter (.inl (f (σ i)).val) =
        2 * ((m₀) x : ℂ) - (e₁).repr (Z₀).parameter (.inl (f i).val) := by
  have hW (i : Fin n) : (Z₀).lowestWeight (planeAxes (e₀) (f i).val) =
      levelWeight α β ε δ t (f i).val :=
    signature_level_weight P hθ D Q C hD s I.weight (Z₀).lowestWeight (Z₀).weight_shift
      h₁ h₂ hg _ (by rw [(f i).property]; exact hx)
  obtain ⟨R,b₀,hb,hp⟩ := matching α β ε δ t hα hβ hx f
  have hc (i l : Fin n) (h : SectionFive.Rows.side (f i).val = SectionFive.Rows.side (f l).val) :
      (Z₀).lowestWeight (planeAxes (e₀) (f i).val) =
      (Z₀).lowestWeight (planeAxes (e₀) (f l).val) := by
    rw [hW,hW]
    exact same_side α β ε δ t hα hβ hx _ _ (f i).property (f l).property h
  obtain ⟨σ,hσ⟩ := signature_fibre_symmetry P hθ D Q C hD s f hx
    (compactPlaneContent_nonneg α β ε δ t) hg (Z₀).inducing (Z₀).lowestType
    (Z₀).lowestWeight (Z₀).lowest.1 (Z₀).lowest.2.1 (Z₀).parameter (Z₀).character
    hc ((m₀) x) R b₀ hb (fun i ↦ by rw [hW,hW]; exact hp i)
  refine ⟨σ,fun i ↦ ?_⟩
  simpa only [signature_parameter_axis P hθ D Q C hD s] using hσ i

/-- At the content grading the restored parameter has symmetric
deviations, counted separately on each nonzero content. -/
theorem signature_content_symmetry
  (hα : Antitone α) (hβ : Antitone β)
  (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
  (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
  (hg : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i)
  (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    SymmetricDifferences (C₂) (fun i ↦ ((e₁).repr (ψ₀) i).re - (C₂) i) := by
  have h := SymmetricDifferences.positive_restored (C₀)
    (fun i ↦ (e₁).repr (Z₀).parameter (.inl i))
    (fun i ↦ (e₁).repr Q.rhoU (.inl i)) (m₀)
    (compactPlaneContent_nonneg α β ε δ t)
    (signature_positive_rho P hθ D Q C hD s hε hδ hg)
    (signature_content_fibre P hθ D Q C hD s I h23 hα hβ h₁ h₂ hg)
  have h' : SymmetricDifferences (C₀)
      (fun i ↦ ((e₁).repr (ψ₀) (.inl i)).re - (C₀) i) := by
    rw [← C.selected_parameter_shift I h23]
    simpa only [map_add,Finsupp.add_apply] using h
  let v := fun i : FullIndex a b ε δ ↦ ((e₁).repr (ψ₀) i).re - (C₂) i
  have he : v = Sum.elim (fun i ↦ ((e₁).repr (ψ₀) (.inl i)).re - (C₀) i)
      (fun j ↦ v (.inr j)) := by
    funext i
    cases i <;> rfl
  change SymmetricDifferences (C₂) v
  rw [he]
  exact SymmetricDifferences.extra_zero (C₀) _ h' (fun j ↦ v (.inr j))

end ClassicalFPP.SectionSix
