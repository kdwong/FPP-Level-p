import ClassicalFPP.SectionSixOriginalCoefficientApplication
import ClassicalFPP.PairRestrictedDualRestriction

/-! The half-determinant on the rational inducing pair. -/

noncomputable section
open CategoryTheory Module ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section Square
variable {D T g : Type u} [CommRing D] [HopfAlgebra ℂ D]
  [CommRing T] [HopfAlgebra ℂ T] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates D g} [P.Presentation] {R : GKCoordinates T g} [R.Presentation]
  (π : GKCoordinates.CompactRestriction P R) (χ : PairCharacter P)
  (z : GroupLike ℂ T) (hz : (z : T) ^ 2 = π.coordinate (χ.value : D))

/-- A rational square root on the covering compact group extends to
a character of the pair. Its differential is forced by the square. -/
def squareRootPairCharacter : PairCharacter R where
  value := z
  differential :=
    { toLinearMap := (2 : ℂ)⁻¹ • χ.differential.toLinearMap
      map_lie' := by
        intro x y
        change (2 : ℂ)⁻¹ * χ.differential ⁅x, y⁆ =
          ⁅(2 : ℂ)⁻¹ * χ.differential x, (2 : ℂ)⁻¹ * χ.differential y⁆
        rw [χ.differential.map_lie, Ring.lie_def, Ring.lie_def]
        ring }
  adjoint := by
    intro x
    have h : LinearMap.rTensor T χ.differential.toLinearMap (R.adjoint.coact x) =
        χ.differential x ⊗ₜ[ℂ] (1 : T) := by
      rw [π.adjoint_eq, LinearMap.comp_apply]
      have eq := LinearMap.congr_fun
        ((LinearMap.rTensor_comp_lTensor g χ.differential.toLinearMap
          π.coordinate.toCoalgHom.toLinearMap).trans
        (LinearMap.lTensor_comp_rTensor g χ.differential.toLinearMap
          π.coordinate.toCoalgHom.toLinearMap).symm) (P.adjoint.coact x)
      simp only [LinearMap.comp_apply, χ.adjoint, LinearMap.lTensor_tmul] at eq
      rw [eq]
      change χ.differential x ⊗ₜ[ℂ] π.coordinate (1 : D) = _
      rw [map_one]
    change LinearMap.rTensor T ((2 : ℂ)⁻¹ • χ.differential.toLinearMap) (R.adjoint.coact x) =
      ((2 : ℂ)⁻¹ • χ.differential x) ⊗ₜ[ℂ] (1 : T)
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, h, TensorProduct.smul_tmul']
  tangent := by
    intro Y
    change (2 : ℂ)⁻¹ * χ.differential (R.inclusion Y) = _
    rw [π.inclusion_eq, LieHom.comp_apply, χ.tangent, ← π.tangent_eq, LinearMap.comp_apply]
    change (2 : ℂ)⁻¹ * tangentFunctional T Y (π.coordinate (χ.value : D)) = _
    rw [← hz, tangentFunctional_groupLike_pow z Y 2]
    norm_num
    ring

end Square

section Borel
variable {A g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D T : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  [CommRing T] [HopfAlgebra ℂ T] (Q : C.BlockInductionCoordinates d B D)
  {R : GKCoordinates T Q.borel} [R.Presentation] (π : GKCoordinates.CompactRestriction Q.borelPair R)
  (z : GroupLike ℂ T)

/-- The determinant restricted from the defining representation to the
original normalized Borel. -/
def inducingDeterminant : PairCharacter Q.borelPair :=
  (unitaryInductionCharactersOfTrace Q (unitaryCoordinateDeterminantCharacter C 1) (1 : ℕ)
    (unitaryCoordinateDeterminantCharacter_differential C 1)).borel

variable (hz : (z : T) ^ 2 = π.coordinate ((inducingDeterminant Q).value : D))

/-- The half-determinant has differential one half the trace on the
original Lie algebra, including its noncompact directions. -/
theorem inducingHalfDeterminant_differential (X : Q.borel) :
    (squareRootPairCharacter π (inducingDeterminant Q) z hz).differential X =
      (C.lie (X : g)).trace / 2 := by
  change (2 : ℂ)⁻¹ * (unitaryCoordinateDeterminantCharacter C 1).differential (X : g) = _
  rw [unitaryCoordinateDeterminantCharacter_differential, Nat.cast_one, one_mul,
    div_eq_mul_inv, mul_comm]

/-- The genuine inducing line is specified by its normalized infinitesimal
action and by its values on the covering compact Cartan. The integer
angular exponents are those of the weight after the common half shift. -/
def HasGenuineInducingCharacter (V : Representations.{u} R) : Prop :=
  Module.finrank ℂ V.V = 1 ∧
    (∀ X w, V.action X w =
      (unitaryNormalizedBorelDifferential Q X + (C.lie (X : g)).trace / 2) • w) ∧
    ∃ a : Fin (p + q) → ℤ, HasUnitaryCompactExponents Q.order a ∧
      ∀ (k : T →ₐ[ℂ] ℂ) w, atPoint k V.coaction w =
        (k (z : T) * ∏ i, unitaryInducingCartanCoordinate Q
          (k.comp π.coordinate.toAlgHom) i ^ a i) • w

theorem inducingHalfDeterminant_lift (W : Representations.{u} Q.borelPair)
    (hW : Q.HasInducingCharacter W) :
    HasGenuineInducingCharacter Q π z
      (pairCharacterTwist (squareRootPairCharacter π (inducingDeterminant Q) z hz)
        (Representations.restrictCompact π W)) := by
  obtain ⟨h₁, h₂, a, ha, hK⟩ := hW
  refine ⟨h₁, ?_, a, ha, ?_⟩
  · intro X w
    refine (pairCharacterTwist_action (squareRootPairCharacter π (inducingDeterminant Q) z hz)
      (Representations.restrictCompact π W) X w).trans ?_
    rw [inducingHalfDeterminant_differential, add_smul]
    exact congrArg (fun y : W.V ↦ y + ((C.lie (X : g)).trace / 2) • (id (α := W.V) w)) (h₂ X w)
  · intro k w
    refine (pairCharacterTwist_atPoint (squareRootPairCharacter π (inducingDeterminant Q) z hz)
      (Representations.restrictCompact π W) k w).trans ?_
    exact (congrArg (fun y : W.V ↦ k (z : T) • y)
      ((Representations.restrictCompact_atPoint π W k w).trans (hK _ w))).trans
        (mul_smul (k (z : T)) _ (w : W.V)).symm

/-- Division by the half-determinant gives the actual rational inducing
coefficient up to isomorphism of pairs. No condition is imposed on the
vanishing or distinctness of any assigned split exponent. -/
theorem genuine_inducing_coefficient_descent (hT : AlgebraicPointsSeparate T)
    (V : Representations.{u} R) (hV : HasGenuineInducingCharacter Q π z V)
    (W : Representations.{u} Q.borelPair) (hW : Q.HasInducingCharacter W) :
    Nonempty (V ≅ pairCharacterTwist (squareRootPairCharacter π (inducingDeterminant Q) z hz)
      (Representations.restrictCompact π W)) := by
  let W' := pairCharacterTwist (squareRootPairCharacter π (inducingDeterminant Q) z hz)
    (Representations.restrictCompact π W)
  have h' : HasGenuineInducingCharacter Q π z W' :=
    inducingHalfDeterminant_lift Q π z hz W hW
  let : FiniteDimensional ℂ V.V := Module.finite_of_finrank_pos (by rw [hV.1]; norm_num)
  let : FiniteDimensional ℂ W'.V := Module.finite_of_finrank_pos (by rw [h'.1]; norm_num)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (hV.1.trans h'.1.symm)
  change Nonempty (V ≅ W')
  refine ⟨Representations.isoOfLinearEquiv e ⟨?_, ?_⟩⟩
  · intro X w
    rw [hV.2.1, h'.2.1]
    exact e.map_smul _ _
  · obtain ⟨a, ha, hk⟩ := hV.2.2
    obtain ⟨b, hb, hk'⟩ := h'.2.2
    have h : a = b := unitaryCompactExponents_unique Q.order ha hb
    subst b
    exact (colinear_of_algebraicPoints hT e.toLinearMap (fun k w ↦ by
      rw [hk, hk']
      exact e.map_smul _ _)).symm

end Borel
end ClassicalFPP.SectionSix
