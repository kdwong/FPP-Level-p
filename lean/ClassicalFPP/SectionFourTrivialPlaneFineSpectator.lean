import ClassicalFPP.SectionFourTrivialPrescribedPlaneFinePoints
import ClassicalFPP.SectionFourTrivialWallCompactPoints
import ClassicalFPP.SectionFourTrivialPrescribedWallBlocks

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "B" grade => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate grade
local notation "K" grade => WithConv ((B grade) →ₐ[ℂ] ℂ)
local notation "O₂" => WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)

section

set_option hygiene false
local notation "fineSplit" => lemma47SplitAxis I e d
local notation "Jp" => (Sum.inl p : J)
local notation "Jq" => (Sum.inr (Sum.inr q) : J)
local notation "hpq" => (Sum.inl_ne_inr : Jp ≠ Jq)
local notation "lab" => (ComplementaryRootSignature.exchangeBlockMap Jp Jq hpq ∘
  lemma47ProductBlockLabel (n := n) e)
local notation "act" => some (⟨Jp,hpq⟩ : {z : J // z ≠ Jq})
local notation "ε" => prescribedPlaneLineSign e p sgn
set_option hygiene true

/-- The section of the active plane group has trivial projection to
the compact factors outside the plane and the moving line. -/
theorem prescribedPlaneFineSection_spectator_eq_one
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin r)
    (d : J → ℝ) (hd : ∀ a, 0 < d a) (he : Function.Injective d)
    (p : Fin R) (q : Fin b) (sgn : Bool)
    (y : Fin r → ℝ) (r₀ : (B y) →ₐc[ℂ] (B fineSplit))
    (hr₀ : r₀.comp (lemma47SplitCompactComplexRestriction y) =
      lemma47SplitCompactComplexRestriction fineSplit)
    (jNew : (K y) →* matrixBlockPoints lab)
    (hjNew : ∀ z, matrixBlockPointsEmbedding lab (jNew z) =
      (originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε) *
        lemma47SignedWallNativePoint y z *
        ((originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε))⁻¹)
    (g : O₂) :
    let gWall : K y := BialgHom.mapDomain r₀ (prescribedPlaneFineSection e d hd he p g)
    ((MonoidHom.snd _ _).comp ((matrixBlockPoints_activeEquiv lab act).toMonoidHom.comp jNew))
      gWall = 1 := by
  intro gWall
  have hnative := prescribedPlaneFineSection_nativeComplement e d hd he p q y sgn r₀ hr₀ g
  funext block
  change jNew gWall block.val = 1
  apply Units.ext
  apply Matrix.ext
  intro row col
  have hlabel (l : Fin 3) : lab (prescribedPlaneLineAxes e p q l) = act := by
    induction l using Fin.lastCases with
    | last =>
      rw [show prescribedPlaneLineAxes e p q (Fin.last 2) = e (.inr ⟨Jq,0⟩) from
        prescribedPlaneLineFrame_line e p q]
      simpa [lemma47ProductBlockLabel] using
        (splitExchangeWallLabels_eq_active Jp Jq hpq Jq).2 (Or.inr rfl)
    | cast l =>
      rw [show prescribedPlaneLineAxes e p q l.castSucc = e (.inr ⟨Jp,l⟩) from
        prescribedPlaneLineFrame_plane e p q l]
      simpa [lemma47ProductBlockLabel] using
        (splitExchangeWallLabels_eq_active Jp Jq hpq Jp).2 (Or.inl rfl)
  have hrow : row.val ∉ Set.range (prescribedPlaneLineAxes e p q) := by
    rintro ⟨l,hl⟩
    exact block.property (row.property.symm.trans (hl ▸ hlabel l))
  let Q := (originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε)
  have hblock := framedWallPoint_blockMatrix lab block.val y Q⁻¹ jNew
    (fun z ↦ by simpa only [inv_inv] using hjNew z) gWall
  rw [inv_inv] at hblock
  calc
    _ = (Q * lemma47SignedWallNativePoint y gWall * Q⁻¹).val row.val col.val :=
      congrFun (congrFun hblock row) col
    _ = (1 : Matrix (Fin r) (Fin r) ℂ) row.val col.val := by
      let point := (originalNativeSymplecticMatrixCoordinates r).points
      let refl := wallSignCompactPoint ε
      change (point refl * point (BialgHom.mapDomain
        (lemma47SplitCompactComplexRestriction y) gWall) * (point refl)⁻¹).val row.val col.val = _
      rw [← map_inv, ← map_mul, ← map_mul]
      exact hnative row.val col.val hrow
    _ = _ := by simp [Matrix.one_apply, Subtype.ext_iff]

end

end ClassicalFPP.SectionFour
