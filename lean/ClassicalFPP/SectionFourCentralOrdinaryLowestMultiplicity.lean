import ClassicalFPP.SectionFourSignCompactRootWeights
import ClassicalFPP.SectionFourCentralOrdinaryMultiplicity
import ClassicalFPP.SectionFourCentralOrdinaryIsotropicInducingCoefficient
import ClassicalFPP.SectionFourSignLowestCoordinateDetection

/-! Multiplicity one for the actual lowest compact type in the prescribed inducing tensor. -/

noncomputable section

open Module Representation TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct MonoidAlgebra Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

private theorem rational_exists_leftInverse
    {A U W : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{u} A)
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A W)
    (I : letI := c; letI := d; Hom ℂ A U W) (hI : Function.Injective I) :
    letI := d
    letI := c
    ∃ G : Hom ℂ A W U, ∀ x, G (I x) = x := by
  let _ := c
  let _ := d
  let K₀ := WithConv (A →ₐ[ℂ] ℂ)
  let ρ := pointRepresentation c
  let σ := pointRepresentation d
  let i : ρ.IntertwiningMap σ := pointHomEquiv hA c d I
  let j := IntertwiningMap.equivLinearMapAsModule ρ σ i
  have hj : Function.Injective j := hI
  let _ : IsSemisimpleModule (MonoidAlgebra ℂ K₀) σ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (@finite_pointRepresentation_semisimple A W _ _ _ _ _ hA hred d)
  obtain ⟨q, hq⟩ := IsSemisimpleModule.extension_property (R := MonoidAlgebra ℂ K₀) j hj
    (LinearMap.id (R := MonoidAlgebra ℂ K₀) (M := ρ.asModule))
  let p := (IntertwiningMap.equivLinearMapAsModule σ ρ).symm q
  exact ⟨(pointHomEquiv hA d c).symm p, fun x ↦ LinearMap.congr_fun hq x⟩

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1)
local notation "r" => m + 1
local notation "A₀" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "B" => centralOrdinaryIsotropicBasis s hs
local notation "V" => Fin r → ℂ
local notation "E[" k "]" => (⋀[ℂ]^k V)

private local instance exteriorFinite (k : ℕ) : FiniteDimensional ℂ E[k] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin r)).exteriorPower k)

private local instance exteriorTensorAddCommGroup (a d : ℕ) :
    AddCommGroup (E[a] ⊗[ℂ] E[d]) := TensorProduct.addCommGroup

/-- On a type embedded in the two exterior columns, the positive
extremal coefficient need only be tested in degree two for one plane.
The remaining planes and lines are retained. -/
theorem centralOrdinaryExteriorInducing_eq_zero_of_planeDegreeTwo
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ RealPlane.planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (τ : CompactType A₀) (hτ : ExteriorTensorDetInverseEmbedding τ)
    (k : Fin s) (x : O →ₐ[ℂ] ℂ)
    (hx : ∀ i, x.comp ((γ) i).toAlgHom =
      RealPlane.planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal i k))
    (hℓ : ∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = 1) :
    let c := corestrictRationalComodule (φ).toCoalgHom τ.action
    letI := c
    letI := Z.coaction
    ∀ F : Hom ℂ O (Fin τ.dim → ℂ) Z.V,
      (∀ u, atPoint x c u = (4 : ℂ) • u →
        R.basis.coord (fun _ ↦ (true, 0)) (F u) = 0) → F = 0 := by
  classical
  intro c F hF
  obtain ⟨a, d, I, hI⟩ := hτ
  let W := E[a] ⊗[ℂ] E[d]
  let C := centralNativeExteriorTensorDetInverse r a d
  let D := corestrictRationalComodule (φ).toCoalgHom C
  letI := τ.action
  letI := C
  letI := D
  letI := c
  letI := Z.coaction
  obtain ⟨G, hG⟩ :=
    rational_exists_leftInverse (compactCoordinateAlgebraicPointsSeparate r)
      (originalCompact_isLinearlyReductive r) τ.action C I hI
  let G₀ : Hom ℂ O W (Fin τ.dim → ℂ) := corestrictHom (φ).toCoalgHom G
  let F₀ : Hom ℂ O W Z.V := F.comp G₀
  let ℓ := R.basis.coord (fun _ ↦ (true, 0))
  let B₀ := ((B).exteriorPower a).tensorProduct ((B).exteriorPower d)
  have hzero : ℓ.comp F₀.toLinearMap = 0 := by
    apply B₀.ext
    intro Q
    change ℓ (F₀ (B₀ Q)) = 0
    by_contra hn
    have hm := centralOrdinaryExteriorInducing_positiveCoordinate_planeDegree hs S R
      F₀.toLinearMap F₀.map_coact Q hn k
    have hdegree := (centralOrdinaryExteriorTensor_singlePlaneDegree hs k x hx hℓ Q).2
    rw [hm, show (2 : ℂ) ^ (2 : ℤ) = 4 by norm_num] at hdegree
    change atPoint x D (B₀ Q) = (4 : ℂ) • B₀ Q at hdegree
    apply hn
    apply hF (G₀ (B₀ Q))
    change atPoint x c (G₀.toLinearMap (B₀ Q)) = (4 : ℂ) • G₀.toLinearMap (B₀ Q)
    rw [atPoint_natural x (c := D) (d := c) G₀.toLinearMap G₀.map_coact, hdegree, map_smul]
  have hz := centralOrdinaryExteriorInducing_zero_of_positiveCoordinate_zero hs S R
    F₀.toLinearMap F₀.map_coact hzero
  apply Hom.ext
  intro u
  rw [Hom.zero_apply]
  have h := LinearMap.congr_fun hz (I u)
  change F (G (I u)) = 0 at h
  simpa only [hG] using h

/-- Restriction to a prescribed plane torus is spanned in degrees from
minus two to two for either exterior-column type. -/
theorem centralOrdinaryExterior_singlePlaneSpan
    (τ : CompactType A₀) (hτ : ExteriorTensorDetInverseEmbedding τ)
    (k : Fin s) (x : O →ₐ[ℂ] ℂ)
    (hx : ∀ i, x.comp ((γ) i).toAlgHom =
      RealPlane.planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal i k))
    (hℓ : ∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = 1) :
    let c := corestrictRationalComodule (φ).toCoalgHom τ.action
    Submodule.span ℂ {u | ∃ z : ℤ, |z| ≤ 2 ∧ atPoint x c u = (2 : ℂ) ^ z • u} = ⊤ := by
  classical
  intro c
  obtain ⟨a, d, I, hI⟩ := hτ
  let W := E[a] ⊗[ℂ] E[d]
  let C := centralNativeExteriorTensorDetInverse r a d
  let D := corestrictRationalComodule (φ).toCoalgHom C
  letI := τ.action
  letI := C
  letI := D
  letI := c
  obtain ⟨G, hG⟩ := rational_exists_leftInverse (compactCoordinateAlgebraicPointsSeparate r)
    (originalCompact_isLinearlyReductive r) τ.action C I hI
  let G₀ : Hom ℂ O W (Fin τ.dim → ℂ) := corestrictHom (φ).toCoalgHom G
  let B₀ := ((B).exteriorPower a).tensorProduct ((B).exteriorPower d)
  let U := {u | ∃ z : ℤ, |z| ≤ 2 ∧ atPoint x c u = (2 : ℂ) ^ z • u}
  have hmem (Q) : G₀ (B₀ Q) ∈ U := by
    let z : ℤ := (∑ i ∈ Q.1.val, centralOrdinaryPlaneDegree hs k i) +
      (∑ i ∈ Q.2.val, centralOrdinaryPlaneDegree hs k i)
    obtain ⟨hz, hQ⟩ := centralOrdinaryExteriorTensor_singlePlaneDegree hs k x hx hℓ Q
    change atPoint x D (B₀ Q) = (2 : ℂ) ^ z • B₀ Q at hQ
    refine ⟨z, hz, ?_⟩
    change atPoint x c (G₀.toLinearMap (B₀ Q)) = (2 : ℂ) ^ z • G₀.toLinearMap (B₀ Q)
    rw [atPoint_natural x (c := D) (d := c) G₀.toLinearMap G₀.map_coact, hQ, map_smul]
  apply top_unique
  intro u _
  change u ∈ Submodule.span ℂ U
  rw [← hG u]
  change G₀ (I u) ∈ Submodule.span ℂ U
  rw [← B₀.sum_repr (I u), map_sum]
  exact Submodule.sum_mem _ fun Q _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem Q))

/-- The compact maps from the actual lowest type to the inducing tensor
of the prescribed discrete planes and sign and trivial lines form a
one-dimensional space. -/
theorem centralOrdinaryLowestInducing_finrank_eq_one
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ RealPlane.planeLie}
    (S : Finset Line) (L : Fin b ≃ S)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs Sᶜ))
    (δ : CompactType A₀) (hlen : r = 2 * s + j + b)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦
        ((if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 : ℤ) : ℂ)))) :
    letI := corestrictRationalComodule (φ).toCoalgHom δ.action
    letI := Z.coaction
    Module.finrank ℂ (Hom ℂ O (Fin δ.dim → ℂ) Z.V) = 1 := by
  classical
  let U := Fin δ.dim → ℂ
  let a := s + j + b
  let d := s + j
  let W := E[a] ⊗[ℂ] E[d]
  let C : TauCeti.Comodule ℂ A W := centralNativeExteriorTensorDetInverse r a d
  let D := corestrictRationalComodule (φ).toCoalgHom C
  let c := corestrictRationalComodule (φ).toCoalgHom δ.action
  let _ := δ.action
  let _ := C
  let _ := D
  let _ := c
  let _ := Z.coaction
  let H := Hom ℂ O U Z.V
  let hA := compactCoordinateAlgebraicPointsSeparate r
  obtain ⟨I, hI, u₀, _, hu₀⟩ := signLowestType_complementaryColumns δ hδ hlen
  obtain ⟨G, hG⟩ := rational_exists_leftInverse hA (originalCompact_isLinearlyReductive r) δ.action C I hI
  let I₀ : Hom ℂ O U W := corestrictHom (φ).toCoalgHom I
  let G₀ : Hom ℂ O W U := corestrictHom (φ).toCoalgHom G
  let M : H →ₗ[ℂ] Hom ℂ O W Z.V :=
    { toFun := fun F ↦ F.comp G₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hM : Function.Injective M := by
    intro F₁ F₂ h
    apply Hom.ext
    intro u
    have hh := congrArg (fun f : Hom ℂ O W Z.V ↦ f (I₀ u)) h
    change F₁ (G (I u)) = F₂ (G (I u)) at hh
    rwa [hG u] at hh
  have ha : s + a = r := by dsimp [a]; omega
  obtain ⟨f, hf⟩ := centralOrdinaryExteriorInducing_exists_embedding hs Sᶜ Z₀ ha
  let e : H →ₗ[ℂ] ℂ := f.comp M
  have he : Function.Injective e := hf.comp hM
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let _ : Module.Finite ℂ H := Module.Finite.of_injective e he
  have hle : Module.finrank ℂ H ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective (f := e) he
  have h1 : Module.finrank ℂ V = (s + b) + d := by simp [d]; omega
  have h2 : Module.finrank ℂ V = s + a := by simp [a]; omega
  let U₁ : Set.powersetCard (Fin r) ((s + b) + d) := ⟨Finset.univ, by simpa using h1⟩
  let U₂ : Set.powersetCard (Fin r) (s + a) := ⟨Finset.univ, by simpa using h2⟩
  let ω := ((B).exteriorPower ((s + b) + d)).coord U₁
  let η := ((B).exteriorPower (s + a)).coord U₂
  have hω : ω ≠ 0 := by
    intro h
    simpa [ω] using LinearMap.congr_fun h ((B).exteriorPower ((s + b) + d) U₁)
  have hη : η ≠ 0 := by
    intro h
    simpa [η] using LinearMap.congr_fun h ((B).exteriorPower (s + a) U₂)
  obtain ⟨F, S₁, S₂, T₁, T₂, t, hF, ht, hnest, hS₁, hS₂, _, hcoef⟩ :=
    centralOrdinaryIsotropicExterior_exists_inducingCoordinate s hs S L Z₀ hA h1 h2 ω hω η hη
  have hsub : T₂.val ⊆ T₁.val := by
    apply Finset.compl_subset_compl.mp
    rw [← hS₁, ← hS₂]
    exact hnest
  have hd : d ≤ a := Nat.le_add_right d b
  have ha' : a ≤ r := by omega
  obtain ⟨u, hu⟩ := exteriorTensorDetInverse_nestedCoordinate_mem_range δ.action ha' hd
    (B) T₁ T₂ hsub I.toLinearMap I.map_coact ⟨u₀, hu₀⟩
  let F₁ : Hom ℂ O W Z.V := ⟨F, hF⟩
  let F₀ : H := F₁.comp I₀
  have hn : F₀ ≠ 0 := by
    intro h
    have hz : F (I u) = 0 := by
      change F₀ u = 0
      rw [h]
      rfl
    have hg := hcoef (I u)
    change I u = _ at hu
    have hpair : (((B).exteriorPower a).tensorProduct ((B).exteriorPower d)) (T₁, T₂) =
        ((B).exteriorPower a) T₁ ⊗ₜ[ℂ] ((B).exteriorPower d) T₂ :=
      Basis.tensorProduct_apply' _ _ (T₁, T₂)
    rw [hz, map_zero, hu, ← hpair, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at hg
    exact ht hg.symm
  exact le_antisymm hle ((Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := H)).mpr ⟨F₀, hn⟩)

end ClassicalFPP.SectionFour
