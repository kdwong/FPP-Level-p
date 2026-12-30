import ClassicalFPP.SectionFourCentralOrdinaryIsotropicFlag
import ClassicalFPP.SectionFourSignPlaneExtremalDualCoefficient
import ClassicalFPP.SectionFourSignExteriorVolumeTranspose

/-! The compact inducing map and its exterior coefficient in the sign case. -/

noncomputable section

open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n k c d : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "V" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V)
local notation "Y" => E[s + k] ⊗[ℂ] E[s]
local notation "W" => E[c] ⊗[ℂ] E[d]
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "γ" => fun i : Fin s ↦
  centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) : AddCommGroup (E[i] ⊗[ℂ] E[j]) :=
  TensorProduct.addCommGroup

/-- The compact inducing map has the two-volume functional of the
opposite exterior flag as its positive extremal coefficient. -/
theorem centralOrdinaryIsotropicExterior_exists_inducingCoefficient
    {l : Type*} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ RealPlane.planeLie}
    (S : Finset Line) (L : Fin k ≃ S)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs Sᶜ))
    (hA : AlgebraicPointsSeparate A)
    (h1 : Module.finrank ℂ V = (s + k) + d) (h2 : Module.finrank ℂ V = s + c)
    (ω : Module.Dual ℂ E[(s + k) + d]) (η : Module.Dual ℂ E[s + c]) :
    let D := corestrictRationalComodule (U := W) (φ).toCoalgHom
      (centralNativeExteriorTensorDetInverse n c d)
    ∃ F : W →ₗ[ℂ] Z.V, F.rTensor O ∘ₗ D.coact = Z.coact ∘ₗ F ∧
      ∀ w : W, Z₀.basis.coord (fun _ ↦ (true, 0)) (F w) =
        signExteriorTensorVolumePair ω η
          (centralOrdinaryIsotropicExteriorVector s hs (fun i ↦ (L i).val) (fun _ ↦ 1)) w := by
  intro D
  let cY : TauCeti.Comodule ℂ A Y := centralNativeExteriorTensorDetInverse n (s + k) s
  let cW : TauCeti.Comodule ℂ A W := centralNativeExteriorTensorDetInverse n c d
  let z (u : Fin s → Bool) : Y :=
    centralOrdinaryIsotropicExteriorVector s hs (fun i ↦ (L i).val) (fun i ↦ if u i then 0 else 1)
  let dY := finiteDual cY hA
  have hχ : ((centralOrdinarySubsetSign s hs Sᶜ : GroupLike ℂ O) : O) *
      ((centralOrdinarySubsetSign s hs Sᶜ : GroupLike ℂ O) : O) = 1 := by
    rw [← pow_two]
    exact centralOrdinarySubsetSign_square s hs Sᶜ
  have hcχ : ((centralOrdinarySubsetSign s hs Sᶜ : GroupLike ℂ O) : O) =
      ∏ q ∈ Sᶜ, (centralOrdinaryLineCharacter s hs q : O) :=
    map_prod (GroupLike.valMonoidHom ℂ O) _ _
  have hz (u : Fin s → Bool) :
      (corestrictRationalComodule (U := Y) (φ).toCoalgHom cY).coact (z u) =
        ∑ t : Fin s → Bool, z t ⊗ₜ[ℂ]
          (((centralOrdinarySubsetSign s hs Sᶜ : GroupLike ℂ O) : O) *
            ∏ i, (γ) i (RealPlane.planeOrthogonalGenericMatrix.det *
              RealPlane.planeOrthogonalPowerCoefficient 2 (t i) (u i))) := by
    rw [hcχ]
    exact centralOrdinaryIsotropicExteriorVector_detInverse_coact s hs S L u
  let _ := cW
  let _ := dY
  let A₁ : Hom ℂ A W (Module.Dual ℂ Y) :=
    ⟨signExteriorTensorVolumeTranspose ω η, signExteriorTensorVolumeTranspose_colinear hA h1 h2 ω η⟩
  let A₂ := corestrictHom (φ).toCoalgHom A₁
  let _ := Z.coaction
  let _ := corestrictRationalComodule (φ).toCoalgHom dY
  let _ := D
  let A₃ : Hom ℂ O (Module.Dual ℂ Y) Z.V :=
    ⟨Z₀.extremalDualCoefficient z, Z₀.extremalDualCoefficient_colinear (φ) cY hA z hχ hz⟩
  refine ⟨(A₃.comp A₂).toLinearMap, (A₃.comp A₂).map_coact, ?_⟩
  intro w
  change Z₀.basis.coord (fun _ ↦ (true, 0)) (Z₀.extremalDualCoefficient z
    (signExteriorTensorVolumeTranspose ω η w)) = _
  rw [Z₀.extremalDualCoefficient_positive_coord, signExteriorTensorVolumeTranspose_apply]
  rfl

/-- For the actual line-sign character the positive inducing coefficient
is a nonzero multiple of the complementary exterior coordinate. The
sign lines are precisely the unpaired axes omitted by the larger dual
column. -/
theorem centralOrdinaryIsotropicExterior_exists_inducingCoordinate
    {l : Type*} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ RealPlane.planeLie}
    (S : Finset Line) (L : Fin k ≃ S)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs Sᶜ))
    (hA : AlgebraicPointsSeparate A)
    (h1 : Module.finrank ℂ V = (s + k) + d) (h2 : Module.finrank ℂ V = s + c)
    (ω : Module.Dual ℂ E[(s + k) + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[s + c]) (hη : η ≠ 0) :
    let B := centralOrdinaryIsotropicBasis s hs
    let D := corestrictRationalComodule (U := W) (φ).toCoalgHom
      (centralNativeExteriorTensorDetInverse n c d)
    ∃ (F : W →ₗ[ℂ] Z.V) (S₁ : Set.powersetCard (Fin n) (s + k))
      (S₂ : Set.powersetCard (Fin n) s)
      (T₁ : Set.powersetCard (Fin n) c) (T₂ : Set.powersetCard (Fin n) d) (t : ℂ),
      F.rTensor O ∘ₗ D.coact = Z.coact ∘ₗ F ∧ t ≠ 0 ∧ S₂.val ⊆ S₁.val ∧
      S₁.val = T₂.valᶜ ∧ S₂.val = T₁.valᶜ ∧
      (∀ q : Line, (centralOrdinaryLineAxis s hs q).val ∉ S₁.val ↔ q ∈ Sᶜ) ∧
      ∀ w : W, Z₀.basis.coord (fun _ ↦ (true, 0)) (F w) =
        t * ((B.exteriorPower c).tensorProduct (B.exteriorPower d)).coord (T₁, T₂) w := by
  classical
  intro B D
  obtain ⟨F, hF, hcoef⟩ :=
    centralOrdinaryIsotropicExterior_exists_inducingCoefficient s hs S L Z₀ hA h1 h2 ω η
  let L' : Fin k ↪ Line := L.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨S₁, S₂, q, hq, hnest, hLine, hflag⟩ :=
    centralOrdinaryIsotropicExteriorVector_nested_basis s hs L' (fun _ ↦ 1)
  have hk₁ : n = (s + k) + d := by simpa using h1
  have hk₂ : n = s + c := by simpa using h2
  let T₁ : Set.powersetCard (Fin n) c := ⟨S₂.valᶜ, by
    change S₂.valᶜ.card = c
    rw [Finset.card_compl, Fintype.card_fin, S₂.prop]
    omega⟩
  let T₂ : Set.powersetCard (Fin n) d := ⟨S₁.valᶜ, by
    change S₁.valᶜ.card = d
    rw [Finset.card_compl, Fintype.card_fin, S₁.prop]
    omega⟩
  have hS₁ : S₁.val = T₂.valᶜ := (compl_compl S₁.val).symm
  have hS₂ : S₂.val = T₁.valᶜ := (compl_compl S₂.val).symm
  obtain ⟨t, ht, hpair⟩ :=
    signExteriorTensorVolumePair_complCoord h1 h2 ω hω η hη B S₁ S₂ T₁ T₂ hS₁ hS₂
  refine ⟨F, S₁, S₂, T₁, T₂, q * t, hF, mul_ne_zero hq ht, hnest, hS₁, hS₂, ?_, ?_⟩
  · intro x
    rw [Finset.mem_compl, hLine]
    apply not_congr
    constructor
    · rintro ⟨i, rfl⟩
      exact (L i).prop
    · intro hx
      exact ⟨L.symm ⟨x, hx⟩, congrArg Subtype.val (L.apply_symm_apply ⟨x, hx⟩)⟩
  · intro w
    rw [hcoef w]
    change signExteriorTensorVolumePair ω η
      (centralOrdinaryIsotropicExteriorVector s hs L' (fun _ ↦ 1)) w = _
    rw [hflag, map_smul, hpair, smul_smul, LinearMap.smul_apply, smul_eq_mul]

end ClassicalFPP.SectionFour
