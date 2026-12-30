import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma47FramedProductRestriction
import ClassicalFPP.SectionFourLemma47TargetDetection
import ClassicalFPP.SectionFourLemma47ReflectionWeight
import ClassicalFPP.DiagonalWeightSubmodule

/-! The first-level assertion for the actual contributing compact product constituents. -/

noncomputable section
open Langlands.HarishChandra
open Matrix WithConv LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "C" => ℂ ⊗[ℝ] A₀
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action
local notation "Η" => matrixDiagonalLie (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "χ" β => (matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : Η → ℂ)

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (l : ℕ) : FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin l) ℝ).incl.toLinearMap Subtype.val_injective
private local instance (δ : CompactType A₀) : LieRingModule (Matrix I I ℂ) (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ (Matrix I I ℂ) (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule.IsIrreducible ℂ (Matrix I I ℂ) (V δ) :=
  originalCompactType_matrixLieIrreducible_algebraic n
    (compactCoordinateAlgebraicPointsSeparate (n + 1)) δ (compactOriginalCoordinate_connected (n + 1))

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "label" => (lemma47ProductBlockLabel (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "pos" => (lemma47ProductBlockPosition (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "eRow" => ((lemma47ProductAxes (R := R) (j := j) (b := b) (m := m)).trans e)
local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "g" => (lemma47CompactIsotropicFrame (n := n + 1) (m := m) (R := R) (j := j) (b := b) e)
local notation "a" => lemma47NativePointOfMatrix (n + 1) (g)
local notation "P" => (lemma47FramedCompactPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d)
local notation "ι" => (lemma47FramedCompactIntoProduct (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he)
local notation "ρK" δ => matrixBlockPointRepresentation label (δ).action
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

theorem original_integral_weights_span (δ : CompactType A₀) (μ : I → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))) :
    (⨆ β : I → ℤ, weightSpace (V δ) (χ β)) = ⊤ := by
  obtain ⟨v, hv, hvD, hvE⟩ := originalCompactType_matrixHighestWeight δ μ hδ
  apply LieSubmodule.toSubmodule_injective
  rw [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule]
  exact matrix_iSup_integral_weightSpace_eq_top μ v hv
    (fun H ↦ by
      have h := hvD H.val.diag
      rw [H.property.diagonal_diag] at h
      exact h) hvE

private theorem diagonal_mem_product_block (H : Η) : H.val ∈ matrixBlockLie label := by
  intro u v h
  exact H.property (fun he ↦ h (congrArg label he))

private def diagonalLieSubspace (δ : CompactType A₀) (U : Subrepresentation (ρK δ)) :
    LieSubmodule ℂ Η (V δ) :=
  { U.toSubmodule with
    lie_mem := fun {X} {v} hv ↦ matrixBlockPointRepresentation_lie_of_stable label δ.action U.toSubmodule
      (fun q _ hz ↦ U.apply_mem_toSubmodule q hz) X.val (diagonal_mem_product_block e X) v hv }

/-- A compact product constituent contributes when its restriction to
the original inducing group admits a nonzero map to the inducing coefficient. -/
def lemma47ProductContributes {T : Type} [AddCommGroup T] [Module ℂ T] (Z : TauCeti.Comodule ℂ B T)
    (τ : CompactType A₀) (U : Subrepresentation (ρK τ)) : Prop :=
  ∃ f : U.toSubmodule →ₗ[ℂ] T, f ≠ 0 ∧ ∀ (q : WithConv (B →ₐ[ℂ] ℂ)) (v : U.toSubmodule),
    f ⟨(ρK τ) (ι q) v, U.apply_mem_toSubmodule (ι q) v.property⟩ = atPoint q.ofConv Z (f v)

/-- A contributing product subrepresentation has an integral highest weight. -/
theorem lemma47_product_exists_highest_weight
    {T : Type} [AddCommGroup T] [Module ℂ T] (Z : TauCeti.Comodule ℂ B T)
    (τ : CompactType A₀) (ν : I → ℤ)
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (U : Subrepresentation (ρK τ)) (hcon : lemma47ProductContributes e d hd he Z τ U) :
    ∃ (κ : I → ℤ) (v : U.toSubmodule), (v : V τ) ≠ 0 ∧
      (v : V τ) ∈ weightSpace (V τ) (χ κ) ∧
      ∀ i j, label i = label j → pos i < pos j → (ρ τ) (Matrix.single i j (1 : ℂ)) v = 0 := by
  obtain ⟨f, hf, _⟩ := hcon
  let U₀ := diagonalLieSubspace e τ U
  obtain ⟨β, y, hy, hyD⟩ := lieSubmodule_map_detects_weight (fun β : I → ℤ ↦ χ β)
    (original_integral_weights_span τ ν hτ) U₀ f hf
  have hy0 : (y : V τ) ≠ 0 := fun h ↦ hy (by rw [show y = 0 from Subtype.ext h, map_zero])
  let Ulie := matrixBlockPointSubspaceEquiv label τ.action U
  obtain ⟨κ, v, hvU, hv, hvD, hvE⟩ :=
    matrixBlock_exists_highest_integral_weight label pos Ulie β (y : V τ) y.property hy0 hyD
  exact ⟨κ, ⟨v, hvU⟩, hv, hvD, hvE⟩

include e d hd he in
/-- Every contributing compact product constituent of a first-level
neighbour has one of the two prescribed raised highest weights. -/
theorem lemma47_original_product_constituent
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (u₀ : Y.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u₀ = ((A : ℂ) * X.trace) • u₀)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u₀ = 0)
    (δ τ : CompactType A₀) (c : RationalRepresentation A₀ (symmetricMatrices I))
    (hc : originalCompactMatrixAction (n + 1) c = symmetricMatrixLieHom)
    (hocc : τ.Occurs (compactPieriTensorCoaction δ c))
    (μ ν : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ (A : ℤ) + 1)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (U : Subrepresentation (ρK τ)) (hU : IsAtom U)
    (κ : I → ℤ) (v : U.toSubmodule) (hv : (v : V τ) ≠ 0)
    (hvD : (v : V τ) ∈ weightSpace (V τ) (χ κ))
    (hvE : ∀ i j, label i = label j → pos i < pos j → (ρ τ) (Matrix.single i j (1 : ℂ)) v = 0) :
    let Z := indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
    lemma47ProductContributes e d hd he Z.coaction τ U →
      (lemma47ProductWeight e κ).RaisedOnce (A : ℤ) k := by
  intro Z hcon
  obtain ⟨f, hf, hfC⟩ := hcon
  let U₀ := diagonalLieSubspace e τ U
  obtain ⟨β, z, hz, hzD⟩ := lieSubmodule_map_detects_weight (fun β : I → ℤ ↦ χ β)
    (original_integral_weights_span τ ν hτ) U₀ f hf
  let row := lemma47ProductWeight e β
  let s := fun i ↦ decide (row.upper i < row.lower i)
  let q := toConv (lemma47SplitReflectionPoint (n := n + 1) (m := m) (R := R) (j := j) (b := b) e d hd he s)
  let σ := lemma47ReflectionAxes e s
  let y : U.toSubmodule := ⟨(ρK τ) (ι q) z, U.apply_mem_toSubmodule (ι q) z.property⟩
  let γ := β ∘ σ
  have hy : f y ≠ 0 := by
    intro hy
    have hh := (hfC q z).symm.trans hy
    have hh' := congrArg (atPoint (q⁻¹).ofConv Z.coaction) hh
    rw [← atPoint_convMul, inv_mul_cancel q, atPoint_convOne, map_zero] at hh'
    exact hz hh'
  have hmat : ((originalNativeSymplecticMatrixCoordinates (n + 1)).points (P q)).val = σ.permMatrix ℂ := by
    let N := (originalNativeSymplecticMatrixCoordinates (n + 1)).points
    rw [lemma47FramedCompactPoint_apply, map_mul N, map_mul N, map_inv N (a), lemma47NativePointOfMatrix_apply]
    exact lemma47SplitReflectionPoint_matrix e d hd he s
  have hyD : ∀ i, (ρ τ) (Matrix.single i i (1 : ℂ)) y = (γ i : ℂ) • (y : V τ) := by
    change ∀ i, (ρ τ) (Matrix.single i i (1 : ℂ)) ((ρK τ) (ι q) z) =
      (γ i : ℂ) • ((ρK τ) (ι q) z)
    rw [lemma47FramedCompactIntoProduct_action e d hd he τ.action q (z : V τ)]
    exact lemma47OriginalDiagonalWeight_perm (n + 1) τ.action β z
      ((lemma47_original_diagonal_units_iff τ.action β z).mp ((mem_weightSpace _ _).mp hzD))
      (P q) σ hmat
  have hyorder : ∀ i, (lemma47ProductWeight e γ).lower i ≤ (lemma47ProductWeight e γ).upper i :=
    lemma47ReflectionAxes_orders e β
  obtain ⟨U', hU'⟩ := exists_isCompl U.toSubmodule
  let p₀ := Submodule.projectionOnto U.toSubmodule U' hU'
  let J := f.comp (p₀.comp (atPoint ((a)⁻¹).ofConv τ.action))
  have hcancel (x : V τ) : J (atPoint (a).ofConv τ.action x) = f (p₀ x) := by
    change f (p₀ (atPoint ((a)⁻¹).ofConv τ.action (atPoint (a).ofConv τ.action x))) = _
    rw [← atPoint_convMul, inv_mul_cancel (a), atPoint_convOne]
  have hJ : J (atPoint (a).ofConv τ.action y) = f y := by
    rw [hcancel]
    exact congrArg f (Submodule.projectionOnto_apply_left hU' y)
  have hJmap (p : B →ₐ[ℂ] ℂ) :
      J (atPoint (p.comp (r).toAlgHom) τ.action (atPoint (a).ofConv τ.action y)) =
        atPoint p Z.coaction (J (atPoint (a).ofConv τ.action y)) := by
    let q := toConv p
    rw [show atPoint (p.comp (r).toAlgHom) τ.action (atPoint (a).ofConv τ.action y) =
      atPoint (a).ofConv τ.action (atPoint (P q).ofConv τ.action y) from lemma47FramedCompact_eval e d τ q y,
      hcancel, hJ]
    rw [← lemma47FramedCompactIntoProduct_action e d hd he τ.action q y]
    let t : U.toSubmodule := ⟨(ρK τ) (ι q) y, U.apply_mem_toSubmodule (ι q) y.property⟩
    exact (congrArg f (Submodule.projectionOnto_apply_left hU' t)).trans (hfC q y)
  have hfit := lemma47_detected_weight_compatible_at e d hd he A hA k hk Y hY u₀ hu₀ hscalar hlower
    τ.action γ y hyD J hJmap (fun h ↦ hy (hJ.symm.trans h)) hyorder
  have hy0 : (y : V τ) ≠ 0 := fun h ↦ hy (by rw [show y = 0 from Subtype.ext h, map_zero])
  have hfirst := lemma47_original_target_detected_weight e (A : ℤ) k δ τ c hc hocc μ ν e₀ hμ
    hμdom hνdom hcap hδ hτ γ y hy0 hyD hfit
  let Ulie := matrixBlockPointSubspaceEquiv label τ.action U
  have hUlie : IsAtom Ulie := ((matrixBlockPointSubspaceEquiv label τ.action).isAtom_iff U).mpr hU
  have hdom : (lemma47ProductWeight e κ).BlockDominates (lemma47ProductWeight e γ) :=
    lemma47ProductBlockDominates e Ulie hUlie κ v v.property hv hvD hvE γ y y.property hy0
      ((mem_weightSpace _ _).mpr ((lemma47_original_diagonal_units_iff τ.action γ y).mpr hyD))
  have hm (i : I) : μ i ≤ (A : ℤ) := by
    rw [hμ]
    rcases e₀.symm i with (j | j) | ((j | j) | j) <;>
      simp [EnlargedCompactWeight.row, EnlargedCompactWeight.original]
  have hc' : HasDiagonalWeight (V τ) (fun i ↦ (lemma47ProductWeight e κ).row ((eRow).symm i)) := by
    have hrow (i : I) : (lemma47ProductWeight e κ).row ((eRow).symm i) = κ i :=
      (lemma47ProductWeight_row e κ ((eRow).symm i)).trans (congrArg κ ((eRow).apply_symm_apply i))
    refine ⟨v, hv, fun H ↦ ?_⟩
    have h := (mem_weightSpace _ _).mp hvD H
    change (ρ τ) (H : Matrix I I ℂ) v = _ at h ⊢
    simpa only [hrow] using h
  obtain ⟨hbound, hpair⟩ := lemma47_original_target_product_caps δ τ c hc hocc (A : ℤ) μ ν hm hμdom hνdom
    hcap hδ hτ (lemma47ProductWeight e κ) (eRow) hc'
  have heq := EnlargedCompactWeight.eq_of_blockDominates_of_raisedOnce (A : ℤ) k hfirst hdom hbound hpair
  rwa [heq]

end ClassicalFPP.SectionFour
