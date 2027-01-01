import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTensorFibre

/-! The plane rotation weights and the scalar on the real sign subgroup. -/
noncomputable section
open Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 630000
set_option maxRecDepth 2400
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionFour.RealPlane OrdinaryInduction OrdinaryInduction.DiscretePlaneTensorRealization
open WithConv

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  {X : Representations.{0} P} {R : IntegralDatum}
  {plane : Fin R.r → g →ₗ⁅ℂ⁆ planeLie}
  {compact : Fin R.r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}
local notation "Pts" => B →ₐ[ℂ] ℂ
local notation "G" => WithConv (B →ₐ[ℂ] ℂ)
local notation "act" => pointRepresentation (B := B) (V := X.V) X.coaction
local notation "entry" => planeEntry (compact := compact)
local notation "e" => Pi.basisFun ℂ R.Axis


variable (T : DiscretePlaneTensorRealization X R.l plane compact chi)
  {c : (B →ₐ[ℂ] ℂ) → Module.End ℂ R.SmallSpace} (M : R.CompactBlocks c compact chi)
open Langlands.RealCoveringGroups

private theorem rotation_on_real (p q : Fin R.r) (j : Fin R.f) :
    rotationScalar (R.plusAxis p) (R.minusAxis q) (R.realAxis j) = 1 := by
  have h₁ : R.realAxis j ≠ R.plusAxis p := fun h ↦ by cases h
  have h₂ : R.realAxis j ≠ R.minusAxis q := fun h ↦ by cases h
  simp [rotationScalar,rotationEntry,h₁,h₂]

private theorem rotation_on_positive (p q : Fin R.r) :
    rotationScalar (R.plusAxis p) (R.minusAxis p) (R.plusAxis q) =
      if q = p then (2 : ℂ) else 1 := by
  have h : R.plusAxis q ≠ R.minusAxis p := fun h ↦ by cases h
  simp [rotationScalar,rotationEntry,h]

include T M in
theorem circle_weight (i : Fin R.r) (p : Pts)
    (h : ∀ a, c p ((e) a) = rotationScalar (R.plusAxis i) (R.minusAxis i) a • (e) a)
    (n : Fin R.r → ℕ) (v : X.V) :
    T.positiveComponent n (atPoint p X.coaction v) =
      (2 : ℂ) ^ ((R.l i : ℤ) + 2 * (n i : ℤ)) * T.positiveComponent n v := by
  rw [positive_on_diagonal T M p _ h]
  have he : (∏ j, rotationScalar (R.plusAxis i) (R.minusAxis i) (R.plusAxis j) ^
      (R.l j + 2 * n j)) = (2:ℂ) ^ (R.l i + 2 * n i) := by
    rw [Finset.prod_eq_single i]
    · rw [rotation_on_positive, if_pos rfl]
    · intro j _ hj
      rw [rotation_on_positive, if_neg hj, one_pow]
    simp
  rw [he, show (R.l i : ℤ) + 2 * (n i : ℤ) = ((R.l i + 2 * n i : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast]
  simp only [rotation_on_real,Finset.prod_const_one,one_mul]

include T M in
theorem line_parity (s : evenAxisSigns (Fin R.f)) (p : Pts)
    (h : ∀ a, c p ((e) a) = signScalar s a • (e) a) (v : X.V) :
    T.positiveComponent 0 (atPoint p X.coaction v) =
      axisCharacterScalar R.odd s * T.positiveComponent 0 v := by
  rw [positive_on_diagonal T M p _ h]
  have ht (i : Fin R.r) : signScalar s (R.plusAxis i) = 1 := rfl
  simp only [ht,one_pow,Finset.prod_const_one,mul_one]
  let φ : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
  have hh : (∏ i ∈ R.odd, signScalar s (R.realAxis i)) = axisCharacterScalar R.odd s := by
    exact (map_prod φ (fun i ↦ s.val i) R.odd).symm
  rw [hh]

def tensorFibre
    (h : R.ReflectionsOn c)
    (a : Fin R.r → (B →ₐ[ℂ] ℂ)) (b : evenAxisSigns (Fin R.f) → (B →ₐ[ℂ] ℂ))
    (ha : ∀ i j, c (a i) ((e) j) = rotationScalar (R.plusAxis i) (R.minusAxis i) j • (e) j)
    (hb : ∀ s j, c (b s) ((e) j) = signScalar s j • (e) j) :
    R.OrientedFibre (act) where
  component := T.positiveComponent
  separates := separates_from_reflections T M h
  torus i := toConv (a i)
  sign s := toConv (b s)
  weights i := circle_weight T M i (a i) (ha i)
  parity s := line_parity T M s (b s) (hb s)

#print axioms circle_weight
#print axioms line_parity
#print axioms tensorFibre
end ClassicalFPP.SectionSix.IntegralDatum
