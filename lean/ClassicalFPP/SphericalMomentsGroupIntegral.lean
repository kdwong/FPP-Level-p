import ClassicalFPP.SphericalMomentsRotations
import ClassicalFPP.SphericalMomentsCompact
import ClassicalFPP.SphericalMomentsActions

/-! The rank-one integral on the coordinate ring of an algebraic compact group. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
open RationalComodule CompactHecke

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
    (hB : AlgebraicPointsSeparate B)

include hB in
/-- The regular functions on the compact group admit the normalized
integral at every real exponent strictly greater than minus the
dimension of the sphere. -/
theorem group_integral
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (z : B) {ι : Type} [Fintype ι] [Nonempty ι] (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (b : ι → B) (ha : ∀ i, compactLeftDifferential (D i) z = -(b i))
    (hb : ∑ i, b i * b i = z * (2-z))
    (hc : ∀ i, compactLeftDifferential (D i) (b i) = z-1)
    {x : ℝ} (hx : 0 < x + Fintype.card ι) :
    ∃ φ : Module.Dual ℂ B, φ 1 = 1 ∧
      ∀ f, HasValue (x : ℂ) (fun m ↦ average Λ z m f) (φ f) :=
  spherical_integral Λ z (fun i ↦ rotation hB (D i)) b (regular_real hx)
    h1 (fun i ↦ integral_rotation hB Λ hΛ (D i)) (locally_finite_laplacian hB D) ha hb hc

/-- The divergence of the compact field and the derivative of the weight
give the two terms of the inducing character. -/
theorem integrate_field
    (Λ : Module.Dual ℂ B) (hΛ : IsLeftIntegral (toConv Λ)) (z : B)
    {x : ℂ} {φ : Module.Dual ℂ B}
    (hφ : ∀ f, HasValue x (fun m ↦ average Λ z m f) (φ f))
    {κ : Type} [Fintype κ] (Y : κ → AlgebraicGroupLieAlgebra ℂ B)
    (b : κ → B) (r : B)
    (hr : ∑ i, b i * compactLeftDifferential (Y i) z = z*r) (χ : ℂ) (f : B) :
    φ ((χ • (1 : B) + (∑ i, compactLeftDifferential (Y i) (b i)) + x • r) * f +
      field (fun i ↦ rotation hB (Y i)) b f) = χ * φ f := by
  let A (i) := rotation hB (Y i)
  let c := ∑ i, A i (b i)
  have hA : ∀ i g, Λ (A i g) = 0 := fun i ↦ integral_rotation hB Λ hΛ (Y i)
  have hv (g : B) : Λ ((-field A b) g) = Λ (c*g) := by
    change Λ (-(field A b g)) = _
    rw [map_neg,field_integral Λ A b hA,neg_mul,map_neg,neg_neg]
  have hz : (-field A b) z = -(z*r) := by
    change -(field A b z) = _
    rw [field_apply]
    exact congrArg Neg.neg hr
  refine character Λ z hφ (-field A b) c r hv hz f _ χ ?_
  change (χ • (1 : B) + c + x • r) * f + field A b f =
    χ • f + (c + x • r) * f - -(field A b f)
  rw [add_assoc (χ • (1 : B)),add_mul,smul_mul_assoc,one_mul,sub_neg_eq_add]

end ClassicalFPP.SphericalMoments
