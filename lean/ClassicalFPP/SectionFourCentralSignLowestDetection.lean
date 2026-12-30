import ClassicalFPP.SectionFourCentralOrdinaryIsotropicInducingCoefficient
import ClassicalFPP.SectionFourSignLowestCoordinateDetection
import ClassicalFPP.SectionFourCentralSignIsotypic
import ClassicalFPP.SectionFourProposition45

/-! Nonvanishing of the mixed sign functional on the actual lowest compact type. -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open WithConv Representation ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1)

local notation "n" => m + 1
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "V₀" => Fin n → ℂ
local notation "M₀" => symmetricMatrices (Fin n)
local notation "E[" i "]" => (⋀[ℂ]^i V₀)
local notation "Line" => @centralOrdinaryLineIndices n s
local notation "axis" => signOrdinaryLineAxis s hs

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) :
    AddCommGroup (E[i] ⊗[ℂ] E[j]) := TensorProduct.addCommGroup

/-- If a moving line is a sign line, the trace times the actual inducing
coefficient is nonzero on the prescribed detecting isotypic component
of the lower noncompact tensor with the lowest compact type. -/
theorem centralSign_inducingFunctional_detected_on_lowest
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ RealPlane.planeLie}
    (S : Finset Line) (L : Fin b ≃ S)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (fun i ↦ centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt)
      (centralOrdinarySubsetSign s hs Sᶜ))
    (δ τ : CompactType A₀) (hlen : n = 2 * s + j + b) (hj : 0 < j)
    (hδ : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦
        ((if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 : ℤ) : ℂ))))
    (hτ : (originalNativeCompactWeightData n).IsHighestWeight τ
      (originalNativeCompactWeight n (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (d : RationalRepresentation A₀ M₀)
    (hd : ∀ (p : K₀) B, atPoint p.ofConv d B =
      dualSymmetricCongruence ((originalNativeSymplecticMatrixCoordinates n).points p) B)
    (D : Finset Line) (q : Line) (hq : q ∈ D) (hqS : q ∉ S) :
    let U := Fin δ.dim → ℂ
    let d₀ := corestrictRationalComodule (φ).toCoalgHom δ.action
    let ρ := (pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)
    ∃ F : U →ₗ[ℂ] Z.V, F.rTensor O ∘ₗ d₀.coact = Z.coact ∘ₗ F ∧
      ∃ x : isotypic (K := K₀) (pointRepresentation (B := A) τ.action) ρ,
        TensorProduct.dualDistrib ℂ M₀ U
          (symmetricTraceDualEquiv (signMovingDiagonal (axis) D) ⊗ₜ[ℂ]
            ((Z₀.basis.coord (fun _ ↦ (true, 0))).comp F)) x.val ≠ 0 := by
  classical
  intro U d₀ ρ
  let B := centralOrdinaryIsotropicBasis s hs
  let c := s + j + b
  let e := s + j
  let W := E[c] ⊗[ℂ] E[e]
  let C : TauCeti.Comodule ℂ A W := centralNativeExteriorTensorDetInverse n c e
  let _ := C
  let _ := δ.action
  let _ := τ.action
  let _ := centralNativeExteriorTensorDetInverse n (s + j - 1 + b) (s + j - 1)
  have hA := compactCoordinateAlgebraicPointsSeparate n
  have hred := originalCompact_isLinearlyReductive n
  have h1 : Module.finrank ℂ V₀ = (s + b) + e := by simp [e]; omega
  have h2 : Module.finrank ℂ V₀ = s + c := by simp [c]; omega
  let R₁ : Set.powersetCard (Fin n) ((s + b) + e) := ⟨Finset.univ, by simpa using h1⟩
  let R₂ : Set.powersetCard (Fin n) (s + c) := ⟨Finset.univ, by simpa using h2⟩
  let ω := (B.exteriorPower ((s + b) + e)).coord R₁
  let η := (B.exteriorPower (s + c)).coord R₂
  have hω : ω ≠ 0 := by
    intro h
    simpa [ω] using LinearMap.congr_fun h (B.exteriorPower ((s + b) + e) R₁)
  have hη : η ≠ 0 := by
    intro h
    simpa [η] using LinearMap.congr_fun h (B.exteriorPower (s + c) R₂)
  obtain ⟨F, S₁, S₂, T₁, T₂, t, hF, ht, hnest, hS₁, hS₂, hline, hcoef⟩ :=
    centralOrdinaryIsotropicExterior_exists_inducingCoordinate s hs S L Z₀ hA h1 h2 ω hω η hη
  obtain ⟨I, hI, u, _, hu⟩ := signLowestType_complementaryColumns δ hδ hlen
  obtain ⟨J, _, w, _, hw⟩ := signDetectingType_complementaryColumns τ hτ hj hlen
  let D₀ := D.map (axis)
  have hB (a : Fin n) (ha : a ∈ D₀) : B a = Pi.basisFun ℂ (Fin n) a := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
    exact centralOrdinaryIsotropicBasis_unpaired s hs p
  have hq₀ : (axis) q ∈ D₀ := Finset.mem_map.mpr ⟨q, hq, rfl⟩
  have hq₁ : (axis) q ∉ S₁.val := (hline q).mpr (Finset.mem_compl.mpr hqS)
  have hn₁ : n = (s + j - 1 + b) + (1 + s) := by omega
  have hn₂ : n = (s + j - 1) + (1 + (s + b)) := by omega
  have hn₃ : n = (s + b) + e := by simpa using h1
  have hn₄ : n = s + c := by simpa using h2
  have hdet := centralSignExterior_movingFunctional_detected τ.action d hd hn₁ hn₂ (Nat.le_add_right s b)
    hn₃ hn₄ J.toLinearMap J.map_coact ⟨w, hw⟩ B S₁ S₂ hnest T₁ T₂ hS₁ hS₂ D₀ hB ((axis) q) hq₀ hq₁
  let ψ := symmetricTraceDualEquiv (signMovingDiagonal id D₀)
  let χ := ((B.exteriorPower c).tensorProduct (B.exteriorPower e)).coord (T₁, T₂)
  let r := pointRepresentation (B := A) d
  let κ := pointRepresentation (B := A) τ.action
  let a := (I.toLinearMap : U →ₗ[ℂ] W)
  have hsub : T₂.val ⊆ T₁.val := by
    apply Finset.compl_subset_compl.mp
    rw [← hS₁, ← hS₂]
    exact hnest
  have hc : c ≤ n := by dsimp [c]; omega
  have he : e ≤ c := Nat.le_add_right e b
  obtain ⟨x, hx⟩ := exteriorTensorDetInverse_nestedCoordinate_detects_on_embedding
    hA hred δ.action κ r a hI I.map_coact hc he
    ⟨u, hu⟩ B T₁ T₂ hsub ψ hdet
  let D₁ := corestrictRationalComodule (U := W) (φ).toCoalgHom C
  let _ := D₁
  let _ := d₀
  let _ := Z.coaction
  let F₁ : Hom ℂ O W Z.V := ⟨F, hF⟩
  let F₀ := F₁.comp (corestrictHom (φ).toCoalgHom I)
  refine ⟨F₀.toLinearMap, F₀.map_coact, x, ?_⟩
  have hψ : symmetricTraceDualEquiv (signMovingDiagonal (axis) D) = ψ := by
    change symmetricTraceDualEquiv (signMovingDiagonal (axis) D) =
      symmetricTraceDualEquiv (signMovingDiagonal id D₀)
    rw [signMovingDiagonal, signMovingDiagonal, Finset.sum_map]
    rfl
  have hφ : (Z₀.basis.coord (fun _ ↦ (true, 0))).comp F₀.toLinearMap = t • χ.comp a := by
    apply LinearMap.ext
    intro z
    exact hcoef (a z)
  rw [hψ, hφ, TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero ht hx

end ClassicalFPP.SectionFour
