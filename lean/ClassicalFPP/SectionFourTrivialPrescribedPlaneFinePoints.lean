import ClassicalFPP.SectionFourTrivialPrescribedPlaneFineActive

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule WithConv Representation Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "B" x => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "O₂" => WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n) (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ p, 0 < d p)
    (he : Function.Injective d) (p : Fin R) (q : Fin b)

local notation "x" => lemma47SplitAxis I e d
local notation "K₀" => WithConv ((B x) →ₐ[ℂ] ℂ)
local notation "P" => lemma47SplitCompactPointProductEquiv e d hd he
local notation "f" => prescribedPlaneLineFrame e p q
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points
local notation "OtherFactors" => ((Fin j ⊕ Fin b) → rootsOfUnity 2 ℂ) ×
  WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)

local notation "planeSection" => prescribedPlaneFineSection e d hd he p
local notation "planeProjection" => prescribedPlaneFineProjection e d hd he p

private theorem prescribedPlaneComplement_blockRow
    (M : ∀ a : J, Matrix (I a) (I a) ℂ)
    (hM : ∀ (a : J) (k : I a), e (.inr ⟨a,k⟩) ∉ Set.range (prescribedPlaneLineAxes e p q) → M a = 1)
    (i j : Fin m ⊕ Sigma I) (hi : e i ∉ Set.range (prescribedPlaneLineAxes e p q)) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (Matrix.blockDiagonal' M) i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) (e i) (e j) := by
  rcases i with i | ⟨a,i⟩
  · rcases j with j | ⟨b,j⟩ <;> simp [Matrix.one_apply, e.injective.eq_iff]
  · rcases j with j | ⟨b,j⟩
    · simp [Matrix.one_apply, e.injective.eq_iff]
    · by_cases hab : a = b
      · subst b
        rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply_eq, hM a i hi]
        simp [Matrix.one_apply, e.injective.eq_iff]
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply_ne M i j hab]
        simp [Matrix.one_apply, e.injective.eq_iff, hab]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2600 in
/-- Plane-only points act trivially on every complementary compact
block after the signed change of frame. -/
theorem prescribedPlaneFineSection_nativeComplement
    (y : Fin n → ℝ) (sgn : Bool) (r : (B y) →ₐc[ℂ] (B x))
    (hr : r.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction x)
    (g : O₂) :
    let v := prescribedPlaneLineSign e p sgn
    let j₀ := wallSignCompactPoint v
    let Z := N (j₀ * BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y)
      (BialgHom.mapDomain r (planeSection g)) * j₀⁻¹)
    ∀ i j : Fin n, i ∉ Set.range (prescribedPlaneLineAxes e p q) →
      Z.val i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  intro v j₀ Z i col hi
  have hplane (a : Fin R) (k : Fin 2)
      (hk : e (.inr ⟨.inl a, k⟩) ∉ Set.range (prescribedPlaneLineAxes e p q)) : a ≠ p := by
    intro h
    subst a
    exact hk ⟨k.castSucc, prescribedPlaneLineFrame_plane e p q k⟩
  have hnat : BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y)
      (BialgHom.mapDomain r (planeSection g)) =
      BialgHom.mapDomain (lemma47SplitCompactComplexRestriction x) (planeSection g) :=
    prescribedPlaneFinePoint_restriction (lemma47SplitCompactComplexRestriction y) r
      (lemma47SplitCompactComplexRestriction x) hr (planeSection g)
  let qUnit : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ) := 1
  let planes (i : Fin R) := ((Pi.mulSingle p g : Fin R → O₂) i).ofConv
  let signs (_ : Fin j ⊕ Fin b) : ℂ := 1
  have hs (a : Fin j ⊕ Fin b) : signs a ^ 2 = 1 := one_pow 2
  let data := lemma47CompactProductPointData qUnit.ofConv planes signs hs
  have hProbe : planeSection g = toConv (lemma47SplitCompactProductPoint e d hd he
      qUnit.ofConv planes signs hs) :=
    lemma47SplitCompactPointProductEquiv_symm_apply e d hd he (Pi.mulSingle p g, 1)
  have hData : lemma47SplitCompactBlockPointsEquiv I e d hd he (planeSection g).ofConv = data :=
    (congrArg (fun z : K₀ ↦ lemma47SplitCompactBlockPointsEquiv I e d hd he z.ofConv) hProbe).trans
      (lemma47SplitCompactProductPoint_data e d hd he qUnit.ofConv planes signs hs)
  have hResidual : data.val.1.val.toBlocks₁₁ + Complex.I • data.val.1.val.toBlocks₁₂ =
      (1 : Matrix (Fin m) (Fin m) ℂ) := by
    change (lemma47CompactProductPointData qUnit.ofConv planes signs hs).val.1.val.toBlocks₁₁ +
      Complex.I • (lemma47CompactProductPointData qUnit.ofConv planes signs hs).val.1.val.toBlocks₁₂ = _
    rw [lemma47CompactProductPointData_residual]
    exact (lemma47NativeCompactPhase_matrix qUnit).symm.trans
      (congrArg Units.val ((originalNativeSymplecticMatrixCoordinates m).points.map_one))
  have hPlaneOne : planeOrthogonalGenericMatrix.map (1 : O₂).ofConv = 1 := by
    apply Matrix.ext
    intro i j
    exact planeOrthogonalGenericMatrix_counit i j
  let M (a : J) : Matrix (I a) (I a) ℂ := (data.val.2 a).val
  have hBlock (a : J) (k : I a) (hk : e (.inr ⟨a,k⟩) ∉ Set.range (prescribedPlaneLineAxes e p q)) :
      M a = 1 := by
    rcases a with a | a
    · change ((lemma47CompactProductPointData qUnit.ofConv planes signs hs).val.2 (.inl a)).val = _
      rw [lemma47CompactProductPointData_plane]
      have hp : planes a = (1 : O₂).ofConv := by
        change ((Pi.mulSingle p g : Fin R → O₂) a).ofConv = _
        rw [Pi.mulSingle_eq_of_ne (hplane a k hk)]
      rw [hp, hPlaneOne, Matrix.mul_one, planeIsotropicChange_mul_inverse]
    · change ((lemma47CompactProductPointData qUnit.ofConv planes signs hs).val.2 (.inr a)).val = _
      rw [lemma47CompactProductPointData_line]
      exact Matrix.diagonal_one
  have hphase := lemma47SplitCompact_nativePhaseMatrix I e d hd he (planeSection g).ofConv
  dsimp only at hphase
  rw [hData, hResidual] at hphase
  let qX : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ) :=
    toConv ((planeSection g).ofConv.comp (lemma47SplitCompactComplexRestriction x).toAlgHom)
  have hqX : BialgHom.mapDomain (lemma47SplitCompactComplexRestriction x) (planeSection g) = qX := rfl
  change (N _).val i col = _
  rw [hnat, hqX, map_mul, map_mul]
  simp only [Units.val_mul]
  have hSign : (N j₀).val = Matrix.diagonal (fun a ↦ if v a then -Complex.I else 1) :=
    wallSignCompactPoint_native v
  have hSignInv : (N j₀⁻¹).val = Matrix.diagonal (fun a ↦ if v a then Complex.I else 1) :=
    wallSignCompactPoint_inv_native v
  rw [hSign, hSignInv]
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective col
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hNative : (N qX).val (e i) (e j) = (1 : Matrix (Fin n) (Fin n) ℂ) (e i) (e j) :=
    (congrFun (congrFun hphase i) j).trans
      (prescribedPlaneComplement_blockRow e p q M hBlock i j hi)
  rw [hNative]
  by_cases hij : e i = e j
  · cases hv : v (e j) <;> simp [Matrix.one_apply, hij, hv, Complex.I_mul_I]
  · simp [Matrix.one_apply, hij]

end ClassicalFPP.SectionFour
