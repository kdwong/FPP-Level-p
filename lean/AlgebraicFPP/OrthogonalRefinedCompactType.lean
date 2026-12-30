import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedUnitAngular
import AlgebraicFPP.OrthogonalRefinedProduct
import AlgebraicFPP.OrthogonalPairedCut
/-! The compact part of the finer unitary Levi maps into the ambient
compact algebra. Conversely its compact projections have the prescribed
block-diagonal support. -/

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

local notation "S₁" => intervalSupport (d₀)
local notation "L₁" => block (φ) (S₁) (X₀)
local notation "L₂" => block (φ) (S₁)ᶜ (X₀)
local notation "ho" => orthogonalCompactOpposite_involutive (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
local notation "F₁" => PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD

open IsotropicRescaling
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "w₀" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "σ" => complexificationConjugation
  (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))
local notation "θ" => complexificationLieEquiv P.theta

variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation] (C' : BottomLayerCartan D Q')
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  {F : UnitarySignatureContext P' p q} {N : UnitaryMatrixCoordinates F}
  {D' L : Type} [CommRing D'] [HopfAlgebra ℂ D'] [CommRing L] [HopfAlgebra ℂ L]
  {d : UnitaryBlockDatum p q} (T : N.BlockInductionCoordinates d D' L)
local notation "d₁" => (dC) (fun i ↦ (basis₀) i C'.compactGrading)
local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E
local notation "L₃" => block (φ) (S₁) Q'.grading.val
local notation "L₄" => block (φ) (S₁)ᶜ Q'.grading.val
local notation "a₀" => fun i : Fin (p + q) ↦ planeAxes (e₀) (R.inclusion (finSumFinEquiv.symm i))
local notation "c₁" => (c₀) ∘ s.unitaryAxis R
local notation "j₀" => LieSubalgebra.inclusion Q'.cartan_le_levi
local notation "J₀" d':arg l':arg => OrthogonalRefinement.product d' T.levi l'
local notation "j₁" d':arg l':arg => (J₀ d' l').toLieHom.comp (LieHom.inl ℂ T.levi (L₄))
open Matrix SectionFour

theorem signature_refined_compact_mem
    (E : F₁) (O : OrthogonalRefinement Q Q' (φ) (S₁)) (e : (L₃) ≃ₗ⁅ℂ⁆ T.levi)
    (he : ∀ x, N.lie (e x).val = (f₁ E) (LieSubalgebra.inclusion O.left x))
    (x : T.levi) (b₁ : Matrix (Fin p) (Fin p) ℂ) (b₂ : Matrix (Fin q) (Fin q) ℂ)
    (hx : N.lie x.val = unitaryBlockDiagonal b₁ b₂) :
    ((J₀ O e) (x,0)).val ∈ P.k := by
  let z := LieSubalgebra.inclusion O.left (e.symm x)
  let y : L₁ := ⟨(θ) z.val,(signatureIntervalCut P hθ D Q C hD).cartan_block _ z.property⟩
  have hz : (f₁ E) z = N.lie x.val := by
    exact (he (e.symm x)).symm.trans
      (congrArg (fun v : T.levi ↦ N.lie v.val) (e.apply_symm_apply x))
  have hy : y = z := by
    apply (f₁ E).injective
    change (f₁ E) y = (f₁ E) z
    have eq := hz.trans hx
    exact (normalizedPlaneFactor_theta P hθ D Q C hD s E z y rfl).trans
      ((congrArg (matrixTheta (c₁)) eq).trans ((s.unitaryAxis_fixed R b₁ b₂).trans eq.symm))
  have hk := (cartan_compact_iff_complexTheta_fixed P z.val).mpr (congrArg Subtype.val hy)
  have ha : ((J₀ O e) (x,0)).val = z.val :=
    (O.product_apply T.levi e x 0).trans (add_zero _)
  exact (congrArg (fun t : 𝔤 ↦ t ∈ P.k) ha).mpr hk

theorem signature_refined_angular_equal
    (E : F₁) (O : OrthogonalRefinement Q Q' (φ) (S₁)) (e : (L₃) ≃ₗ⁅ℂ⁆ T.levi)
    (he : ∀ x, N.lie (e x).val = (f₁ E) (LieSubalgebra.inclusion O.left x))
    (X : Q'.l) (hx : X.val ∈ P.k) (i j : Fin (p+q))
    (hn : T.blockRealization.matrix (((J₀ O e).symm X).1) i j ≠ 0) :
    d.angularWeight (finSumFinEquiv.symm i) = d.angularWeight (finSumFinEquiv.symm j) := by
  let x := ((J₀ O e).symm X).1
  let z := LieSubalgebra.inclusion O.left (e.symm x)
  have hz : z.val ∈ P.k := O.first_compact T.levi e X hx
  have h : (f₁ E) z = N.lie x.val := by
    exact (he (e.symm x)).symm.trans
      (congrArg (fun v : T.levi ↦ N.lie v.val) (e.apply_symm_apply x))
  have ht := normalizedPlaneFactor_theta P hθ D Q C hD s E z z
    ((cartan_compact_iff_complexTheta_fixed P z.val).mp hz).symm
  rw [h] at ht
  apply s.unitaryAxis_angular R d i j
  · by_contra hh
    exact hn ((matrixTheta_eq_self_iff _ _).mp ht.symm i j hh)
  by_contra hh
  exact hn ((T.levi_entries x.val).mp x.property i j hh)

end ClassicalFPP.SectionSix
