import ClassicalFPP.SectionFourCentralOrdinaryLineParity

/-! Support of the positive extremal coefficient in the actual exterior tensor. -/

noncomputable section

open Module ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s a b : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "B" => centralOrdinaryIsotropicBasis s hs
local notation "W" => (⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ))
local notation "C" => corestrictRationalComodule (φ).toCoalgHom (centralNativeExteriorTensorDetInverse n a b)

private local instance : AddCommGroup W := TensorProduct.addCommGroup

/-- An exterior monomial detected by the positive extremal inducing
coefficient has degree two on every paired plane. -/
theorem centralOrdinaryExteriorInducing_positiveCoordinate_planeDegree
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (F : W →ₗ[ℂ] Z.V) (hF : F.rTensor O ∘ₗ (C).coact = Z.coact ∘ₗ F)
    (Q : Set.powersetCard (Fin n) a × Set.powersetCard (Fin n) b)
    (hQ : R.basis.coord (fun _ ↦ (true, 0))
      (F (((B).exteriorPower a).tensorProduct ((B).exteriorPower b) Q)) ≠ 0) (k : Fin s) :
    (∑ i ∈ Q.1.val, centralOrdinaryPlaneDegree hs k i) +
      (∑ i ∈ Q.2.val, centralOrdinaryPlaneDegree hs k i) = 2 := by
  let ℓ := R.basis.coord (fun _ ↦ (true, 0))
  let z (i : Fin s) := centralOrdinarySinglePlaneDiagonal i k
  obtain ⟨x, hγ, hℓ, hx⟩ :=
    centralOrdinaryInducing_exists_monomialPoint hs S R z (fun _ ↦ false) (fun _ ↦ 1)
      (fun _ ↦ one_pow 2)
  have hpos : ℓ.comp (atPoint x Z.coaction) = (4 : ℂ) • ℓ := by
    apply R.basis.ext
    intro u
    change ℓ (atPoint x Z.coaction (R.basis u)) = (4 : ℂ) • ℓ (R.basis u)
    rw [hx]
    simp only [Bool.false_eq_true, if_false, Finset.prod_const_one, one_mul, Prod.mk.eta, map_smul]
    by_cases hu : u = (fun _ ↦ (true, 0))
    · subst u
      simp only [ite_true, mul_zero, add_zero]
      have he (i : Fin s) (hi : i ≠ k) : ((z i : ℂˣ) : ℂ) ^ 2 = 1 := by
        simp [z, centralOrdinarySinglePlaneDiagonal, hi]
      rw [Finset.prod_eq_single k (fun i _ hi ↦ he i hi) (by simp)]
      norm_num [z, centralOrdinarySinglePlaneDiagonal]
    · have hzero : ℓ (R.basis u) = 0 := by
        simp only [ℓ, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg hu]
      rw [hzero, smul_zero, smul_zero]
  let t := (∑ i ∈ Q.1.val, centralOrdinaryPlaneDegree hs k i) +
    (∑ i ∈ Q.2.val, centralOrdinaryPlaneDegree hs k i)
  let u := ((B).exteriorPower a).tensorProduct ((B).exteriorPower b) Q
  have hu : atPoint x (C) u = (2 : ℂ) ^ t • u :=
    (centralOrdinaryExteriorTensor_singlePlaneDegree hs k x hγ hℓ Q).2
  have he : ℓ (atPoint x Z.coaction (F u)) = (4 : ℂ) • ℓ (F u) :=
    LinearMap.congr_fun hpos (F u)
  rw [atPoint_natural x F hF, hu, map_smul, map_smul] at he
  have hz : (2 : ℂ) ^ t = (2 : ℂ) ^ (2 : ℤ) := by
    rw [show (2 : ℂ) ^ (2 : ℤ) = 4 by norm_num]
    exact mul_right_cancel₀ hQ he
  have hz' : (2 : ℝ) ^ t = (2 : ℝ) ^ (2 : ℤ) := by
    simpa only [norm_zpow, Complex.norm_ofNat] using congrArg norm hz
  exact (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hz'

/-- The positive extremal inducing coefficient has even exterior occupancy
on a line carrying the sign character and odd occupancy on a trivial line. -/
theorem centralOrdinaryExteriorInducing_positiveCoordinate_lineParity
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (F : W →ₗ[ℂ] Z.V) (hF : F.rTensor O ∘ₗ (C).coact = Z.coact ∘ₗ F)
    (Q : Set.powersetCard (Fin n) a × Set.powersetCard (Fin n) b)
    (hQ : R.basis.coord (fun _ ↦ (true, 0))
      (F (((B).exteriorPower a).tensorProduct ((B).exteriorPower b) Q)) ≠ 0)
    (q : Line) :
    let i := (centralOrdinaryLineAxis s hs q).val
    ((if i ∈ Q.1.val then (1 : ℕ) else 0) + (if i ∈ Q.2.val then 1 else 0)) % 2 =
      if q ∈ S then 0 else 1 := by
  intro i
  let ℓ := R.basis.coord (fun _ ↦ (true, 0))
  let ε (p : Line) : ℂ := if p = q then -1 else 1
  have hε (p : Line) : ε p ^ 2 = 1 := by by_cases hp : p = q <;> simp [ε, hp]
  obtain ⟨x, hγ, hℓ, hx⟩ :=
    centralOrdinaryInducing_exists_monomialPoint hs S R (fun _ ↦ 1) (fun _ ↦ false) ε hε
  let χ : ℂ := if q ∈ S then -1 else 1
  have hp : (∏ p ∈ S, ε p) = χ := by
    simp only [ε, χ, Finset.prod_ite_eq']
  have hscalar : atPoint x Z.coaction = χ • LinearMap.id := by
    apply R.basis.ext
    intro v
    rw [hx]
    simp only [Bool.false_eq_true, if_false, Units.val_one, inv_one, ite_self, one_pow,
      Finset.prod_const_one, mul_one, Prod.mk.eta, hp, LinearMap.smul_apply, LinearMap.id_apply]
  let u := ((B).exteriorPower a).tensorProduct ((B).exteriorPower b) Q
  let d (T : Finset (Fin n)) : ℕ := if i ∈ T then 1 else 0
  have hu : atPoint x (C) u = (-1 : ℂ) ^ (1 + d Q.1.val + d Q.2.val) • u :=
    centralOrdinaryExteriorTensor_singleLineSign hs q x hγ hℓ Q
  have h : F (atPoint x (C) u) = χ • F u := by
    rw [← atPoint_natural x F hF, hscalar, LinearMap.smul_apply, LinearMap.id_apply]
  rw [hu, map_smul] at h
  have he : (-1 : ℂ) ^ (1 + d Q.1.val + d Q.2.val) = χ := by
    have h' := congrArg ℓ h
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h'
    exact mul_right_cancel₀ hQ h'
  by_cases hS : q ∈ S <;> by_cases h₁ : i ∈ Q.1.val <;> by_cases h₂ : i ∈ Q.2.val <;>
    norm_num [d, χ, hS, h₁, h₂] at he <;> norm_num [hS, h₁, h₂]

end ClassicalFPP.SectionFour
