import AlgebraicFPP.OrthogonalFibreAxes
import AlgebraicFPP.MatrixFactorSymmetry

/-! Reflection symmetry at a positive eigenvalue, allowing an arbitrary orthogonal zero factor. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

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

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val


variable {w : Fin a ⊕ Fin b → ℝ} {x : ℝ} {n : ℕ}
  (f : Fin n ≃ {i // w i = x})
local notation "S₀" => fibreSupport (d₀) x
local notation "F₀" => PairedLevel (opp) (S₀) (d₀) (x : ℂ) (s.fibreAxis f)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD
local notation "L₀" E:arg => PairedLevel.matrixProduct E (φ) (X₀) (hdiag) Q.l
  (OrthogonalCut.mem_levi Q)
local notation "A₀'" => planeAxes (e₀)
local notation "j₀" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "c₁" => ((c₀) ∘ s.fibreAxis f)

open PolarRestriction
local notation "sd" => (fun i ↦ SectionFive.Rows.side (f i).val)
local notation "a₁" => (fun i ↦ (A₀') (f i).val)

theorem signature_fibre_symmetry [Nonempty (Fin n)]
    (hx : 0 < x) (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = w i)
    (X : Representations.{0} Q.leviPair) (τ : LeviCompactType B) (ζ : Dual ℂ D.h)
    (ho : τ.Occurs X.coaction) (hζ : C.IsLeviHighestWeight τ ζ)
    (lam : Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X lam)
    (hc : ∀ i l, (sd) i = (sd) l → ζ ((a₁) i) = ζ ((a₁) l))
    (m : ℂ) (R : Frame (sd)) (b₀ : Bool) (hb : b₀ = true → ∀ i, R.mate i ≠ i)
    (hp : ∀ i, ζ ((a₁) i) + ζ ((a₁) (R.permutation b₀ i)) = 2*m) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, lam (C.includeCompact ((a₁) (σ i))) =
      2*m - lam (C.includeCompact ((a₁) i)) := by
  letI : IsLieAbelian Q.C.h := signature_full_abelian P hθ D Q C hD
  have E : F₀ := s.fibreAxis_level f (basis₀) C.compactGrading hx hw (fun i ↦
    Complex.ext ((hg i).trans (Complex.ofReal_re _).symm)
      ((signature_oriented_grading_real P hθ D Q C hD s i).trans (Complex.ofReal_im _).symm))
  have ht : ∀ Y, ((φ) (complexificationLieEquiv P.theta Y)).val =
      matrixTheta (c₀) ((φ) Y).val := by
    intro Y
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta _ _ _ _ Y
  have hcol : (c₁) = (sd) := funext (signature_fibre_color s f)
  refine MatrixFactor.symmetric C (L₀ E) (a₁) (signature_fibre_axis P hθ D Q C hD s f E)
    (sd) ?_ ?_ X τ ζ ho hζ lam hχ hc m R b₀ hb hp
  · intro Y hY i l h
    exact (congrFun hcol i).symm.trans
      ((E.matrixProduct_compact_entry (hdiag) (c₀) ht Y hY i l h).trans (congrFun hcol l))
  intro i l _ h
  exact E.matrixProduct_compact_unit (hdiag) (c₀) ht i l ((congrFun hcol i).trans (h.trans (congrFun hcol l).symm))

end ClassicalFPP.SectionSix
