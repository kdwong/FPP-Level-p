import ClassicalFPP.SectionFourCentralOrdinaryNativeBasis
import ClassicalFPP.SectionFourSignExteriorMinor
import ClassicalFPP.SectionFourSignExteriorFlags
import ClassicalFPP.SectionFourCentralSignDetectionTensor
import ClassicalFPP.RegularHomTranslation

/-! Fibre degrees in the exterior powers of the ordinary compact defining action. -/

noncomputable section

open Matrix Module TauCeti.Comodule WithConv ClassicalFPP.RationalComodule Set.powersetCard
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
local notation "R" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "B" => centralOrdinaryNativeBasis s hs
local notation "D" => corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
local notation "E[" i "]" => (⋀[ℂ]^i (Fin n → ℂ))

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) :
    AddCommGroup (E[i] ⊗[ℂ] E[j]) := TensorProduct.addCommGroup

private local instance {a b : ℕ} :
    AddCommGroup ((E[1] ⊗[ℂ] E[1]) ⊗[ℂ] (E[a] ⊗[ℂ] E[b])) := TensorProduct.addCommGroup

/-- The defining action at every point of the full ordinary compact
coordinate algebra preserves the individual split-axis fibres. -/
theorem centralOrdinaryNativeBasis_atPoint_fibre_support (p : R →ₐ[ℂ] ℂ)
    (i j : Fin n) (hij : centralSplitAxis s hs i ≠ centralSplitAxis s hs j) :
    (B).coord i (atPoint p (D) (B j)) = 0 := by
  let _ := D
  have h := (matrixCoefficient_atPoint (D) (toConv p) ((B).coord i) (B j)).symm
  change (B).coord i (atPoint p (D) (B j)) = p (coefficientMatrix (C := R) (B) i j) at h
  rw [h, centralOrdinaryNativeBasis_coefficients s hs]
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  let F := centralOrdinaryComplexFiberCoefficient s hs
  change p (Matrix.blockDiagonal' F (e.symm i) (e.symm j)) = 0
  have hz : Matrix.blockDiagonal' F (e.symm i) (e.symm j) = 0 :=
    Matrix.blockDiagonal'_apply_ne F (e.symm i).2 (e.symm j).2 hij
  rw [hz, map_zero]

/-- A nonzero exterior coefficient in the restricted defining action
preserves the number of exterior axes on each actual split-axis fibre. -/
theorem centralOrdinaryNativeExterior_preserves_fibre_degree
    {k : ℕ} (p : R →ₐ[ℂ] ℂ) (S T : Set.powersetCard (Fin n) k)
    (h : ((B).exteriorPower k).coord S
        (atPoint p (exteriorPowerComodule (D) k) ((B).exteriorPower k T)) ≠ 0)
    (q : Fin (n - s)) :
    (Finset.univ.filter fun i ↦ centralSplitAxis s hs (ofFinEmbEquiv.symm S i) = q).card =
      (Finset.univ.filter fun j ↦ centralSplitAxis s hs (ofFinEmbEquiv.symm T j) = q).card := by
  rw [exteriorPower_atPoint] at h
  exact @exteriorPower_coordinate_ne_zero_implies_equal_fibre_card
    (Fin n) (Fin (n - s)) (Fin n → ℂ) inferInstance inferInstance inferInstance inferInstance k
    (B) (atPoint p (D)) (centralSplitAxis s hs) (centralOrdinaryNativeBasis_atPoint_fibre_support s hs p)
    S T h q

/-- A nonzero coefficient of the determinant-twisted exterior tensor
preserves the individual fibre degrees of both columns. -/
theorem centralOrdinaryNativeExteriorTensor_preserves_fibre_degrees
    {a b : ℕ} (p : R →ₐ[ℂ] ℂ)
    (S₁ T₁ : Set.powersetCard (Fin n) a) (S₂ T₂ : Set.powersetCard (Fin n) b)
    (h : (((B).exteriorPower a).tensorProduct ((B).exteriorPower b)).coord (S₁, S₂)
      (atPoint (p.comp (φ).toAlgHom) (centralNativeExteriorTensorDetInverse n a b)
        ((B).exteriorPower a T₁ ⊗ₜ[ℂ] (B).exteriorPower b T₂)) ≠ 0)
    (q : Fin (n - s)) :
    ((Finset.univ.filter fun i ↦ centralSplitAxis s hs (ofFinEmbEquiv.symm S₁ i) = q).card =
      (Finset.univ.filter fun j ↦ centralSplitAxis s hs (ofFinEmbEquiv.symm T₁ j) = q).card) ∧
    ((Finset.univ.filter fun i ↦ centralSplitAxis s hs (ofFinEmbEquiv.symm S₂ i) = q).card =
      (Finset.univ.filter fun j ↦ centralSplitAxis s hs (ofFinEmbEquiv.symm T₂ j) = q).card) := by
  have hD : atPoint p (D) = atPoint (p.comp (φ).toAlgHom) (centralNativeCompactDefining n) := by
    apply LinearMap.ext
    intro v
    change LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map LinearMap.id (φ).toLinearMap ((centralNativeCompactDefining n).coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  rw [exteriorTensorDetInverse_atPoint, ← hD, ← exteriorPower_atPoint, ← exteriorPower_atPoint] at h
  let x := atPoint p (exteriorPowerComodule (D) a) ((B).exteriorPower a T₁)
  let y := atPoint p (exteriorPowerComodule (D) b) ((B).exteriorPower b T₂)
  let z := (p.comp (φ).toAlgHom) ((centralNativeDeterminant n)⁻¹ : GroupLike ℂ _)
  have hprod : z • (((B).exteriorPower a).coord S₁ x * ((B).exteriorPower b).coord S₂ y) ≠ 0 := by
    change (((B).exteriorPower a).tensorProduct ((B).exteriorPower b)).coord (S₁, S₂)
      (z • (x ⊗ₜ[ℂ] y)) ≠ 0 at h
    simpa only [map_smul, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
      mul_comm (((B).exteriorPower b).repr y S₂) (((B).exteriorPower a).repr x S₁)] using h
  have hn : ((B).exteriorPower a).coord S₁ x * ((B).exteriorPower b).coord S₂ y ≠ 0 := by
    intro hz
    exact hprod (by rw [hz, smul_zero])
  exact ⟨centralOrdinaryNativeExterior_preserves_fibre_degree s hs p S₁ T₁
      (fun hz ↦ hn (by rw [hz, zero_mul])) q,
    centralOrdinaryNativeExterior_preserves_fibre_degree s hs p S₂ T₂
      (fun hz ↦ hn (by rw [hz, mul_zero])) q⟩

/-- The actual moving squares remain the degree-one squares in the
ordinary fibre basis. In that basis the product of the trace functional
and the tensor coordinate gives the complementary exterior wedges. -/
theorem centralOrdinaryNativeExterior_moving_functional
    {a b c d : ℕ}
    (h₁ : Module.finrank ℂ (Fin n → ℂ) = a + d)
    (h₂ : Module.finrank ℂ (Fin n → ℂ) = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0)
    (S₁ : Set.powersetCard (Fin n) a) (S₂ : Set.powersetCard (Fin n) b)
    (T₁ : Set.powersetCard (Fin n) c) (T₂ : Set.powersetCard (Fin n) d)
    (hS₁ : S₁.val = T₂.valᶜ) (hS₂ : S₂.val = T₁.valᶜ)
    (J : Finset (centralOrdinaryLineIndices (n := n) s)) :
    let u (i : Fin n) := exteriorPower.ιMulti ℂ 1 (fun _ ↦ B i)
    let χ := (((B).exteriorPower c).tensorProduct ((B).exteriorPower d)).coord (T₁, T₂)
    let ζ := symmetricTraceDualEquiv (signMovingDiagonal (signOrdinaryLineAxis s hs) J)
    ∃ t : ℂ, t ≠ 0 ∧ centralSignDetectionTensorMap h₁ h₂ ω hω η hη
      (TensorProduct.dualDistribEquiv ℂ (symmetricMatrices (Fin n)) (E[c] ⊗[ℂ] E[d]) (ζ ⊗ₜ[ℂ] χ)) =
      t • ∑ q ∈ J, (u (signOrdinaryLineAxis s hs q) ⊗ₜ[ℂ] u (signOrdinaryLineAxis s hs q)) ⊗ₜ[ℂ]
        ((B).exteriorPower a S₁ ⊗ₜ[ℂ] (B).exteriorPower b S₂) :=
  centralSignDetectionTensorMap_moving_value_in_basis h₁ h₂ ω hω η hη (B) S₁ S₂ T₁ T₂
    hS₁ hS₂ (signOrdinaryLineAxis s hs) J
    (fun q _ ↦ centralOrdinaryNativeBasis_unpaired s hs (signOrdinaryLineAxis s hs q)
      ⟨q.prop, q.val.isLt⟩)

end ClassicalFPP.SectionFour
