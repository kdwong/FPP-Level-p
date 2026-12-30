import ClassicalFPP.SectionEightFineCoefficient
import ClassicalFPP.SectionEightFineMatching
import ClassicalFPP.SectionEightFineShift
import ClassicalFPP.SectionEightComponentParameter
import AlgebraicFPP.Symplectic.FibreSymmetry
import AlgebraicFPP.Symplectic.RestoredSymmetry

/-! Negation invariance on each fibre of the restored parameter of the selected inducing representation. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.signedContent)
local notation "j₀" => Sites.fineAxis S
local notation "D₀" => Sites.fineEigen S
local notation "S₀" => Sites.fineSign S
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "ι₀" => LieSubalgebra.inclusion Q.cartan_le_levi
namespace StarCoordinates
open PolarRestriction
local notation "M₁" => StarCoordinates.fineRealization C V S hg
local notation "a₁" => StarCoordinates.fineBasis C V S
local notation "e₁" => StarCoordinates.fineCompact C S
local notation "s₁" => (fun i ↦ side ((j₀) i))
variable (ξ : Module.Dual ℂ D.h)
local notation "W₁" => (fun i ↦ ξ ((e₁) i))

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  (hord : StrictAnti S.val)
  (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
  (X : Representations.{0} Q.leviPair) (τ : LeviCompactType F)
  (ho : τ.Occurs X.coaction) (hθ : V.IsLeviHighestWeight τ ξ)
  (ν : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X ν)

include hg hord he ho hθ hχ in
theorem fine_block_symmetry (x : ℝ) (m : ℕ) [Nonempty (Fin m)]
    (e : Fin m ≃ {i // S.content i = x}) :
    ∃ π : Equiv.Perm (Fin m), ∀ i, (a₁).dualBasis.repr ν (e (π i)).val =
      2 * (S.fineCentre x : ℂ) - (a₁).dualBasis.repr ν (e i).val := by
  have hc : ∀ i j, S.content i = S.content j → (s₁) i = (s₁) j → (W₁) i = (W₁) j := by
    intro i j hij hs
    simp only [C.fine_lowest V S hg ξ he]
    exact S.orientedLowest_same hord i j hij hs
  obtain ⟨v,r,hn,hd,hf⟩ := C.fine_coefficient V S hg ξ X τ ho hθ hc
  obtain ⟨R,b,hb,hm⟩ := S.fine_matching hord x e
  apply (M₁).symmetric (Q := Q) e (C.fine_cartan_diagonal V S hg) X ν hχ v r hn (a₁)
    (C.fine_cartan_single V S hg) (s₁) (W₁) hd hf (S.fineCentre x) R b hb
  intro i
  simp only [C.fine_lowest V S hg ξ he]
  exact hm i

include hg hord he ho hθ hχ in
theorem fine_symmetry :
    SymmetricDifferences S.content (fun i ↦
      C.oriented S ((ν + Q.rhoU).comp V.includeCompact) i - S.content i) := by
  have h := SymmetricDifferences.restored S.content
    (fun i ↦ (a₁).dualBasis.repr ν i) (fun i ↦ (a₁).dualBasis.repr Q.rhoU i)
    S.fineCentre (C.fine_radical_restore V S hg)
    (C.fine_block_symmetry V S hg ξ hord he X τ ho hθ ν hχ)
  have heq (i : Fin n) : C.oriented S ((ν + Q.rhoU).comp V.includeCompact) i =
      ((a₁).dualBasis.repr ν i + (a₁).dualBasis.repr Q.rhoU i).re := by
    rw [← Finsupp.add_apply,← map_add,C.fineBasis_repr,oriented]
    simp [Complex.mul_re]
  simpa only [heq] using h

end StarCoordinates

end ClassicalFPP.SectionEight
