import SharedGK.Modules.Basic
import AlgebraicFPP.DiscretePlaneComponents
import ClassicalFPP.SectionSixInducingAxes

/-! Compact coefficients of the ordinary inducing representation of Lemma 6.3. -/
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


def circleIndex (R : IntegralDatum) (i : Fin R.r) (s : Bool) :=
  if s then R.plusAxis i else R.minusAxis i

/-- In Euclidean coordinates the two discrete-series eigenvectors
are $u+iv$ and $u-iv$. In the small row the corresponding basis vectors
are $u+iv$ and $(u-iv)/2$, so the second column must be doubled. -/
def circleScale (s : Bool) : ℂ := if s then 1 else 2

theorem circleScale_ne (s : Bool) : circleScale s ≠ 0 := by
  cases s <;> norm_num [circleScale]

/-- Each orthogonal matrix on a discrete plane is read on that plane
in the small defining representation. The remaining character is the
product of the specified line entries. -/
structure CompactBlocks (R : IntegralDatum) (c : (B →ₐ[ℂ] ℂ) → Module.End ℂ R.SmallSpace)
    (compact : Fin R.r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B)
    (chi : GroupLike ℂ B) : Prop where
  plane_on : ∀ p i t s, planeEntry (compact := compact) p i t s =
    (circleScale s / circleScale t) * c p (Pi.basisFun ℂ _ (R.circleIndex i s)) (R.circleIndex i t)
  line_on : ∀ p, p (chi : B) = ∏ j ∈ R.odd,
    c p (Pi.basisFun ℂ _ (R.realAxis j)) (R.realAxis j)

variable (T : DiscretePlaneTensorRealization X R.l plane compact chi)
  {c : (B →ₐ[ℂ] ℂ) → Module.End ℂ R.SmallSpace} (M : R.CompactBlocks c compact chi)

include T M in
theorem same_compact_action {p q : B →ₐ[ℂ] ℂ} (h : c p = c q) :
    atPoint p X.coaction = atPoint q X.coaction := by
  apply T.atPoint_eq_of_same_data
  · rw [M.line_on,M.line_on,h]
  intro i t s
  rw [M.plane_on,M.plane_on,h]

/-- The reflections in an arbitrary subset of planes are available
when there is a real line on which to compensate their determinant. -/
def ReflectionsOn (R : IntegralDatum) (c : (B →ₐ[ℂ] ℂ) → Module.End ℂ R.SmallSpace) : Prop :=
  ∀ t : Fin R.r → Bool, ∃ (p : Pts) (z : Fin R.r → ℂ), (∀ i, z i ≠ 0) ∧
    ∀ i s, c p (Pi.basisFun ℂ _ (R.circleIndex i s)) (R.plusAxis i) =
      if t i = s then z i else 0

include T M in
theorem separates_from_reflections (h : R.ReflectionsOn c) (v : X.V)
    (hv : ∀ k : G, ∀ n, T.positiveComponent n ((act) k v) = 0) : v = 0 := by
  apply T.basis.repr.injective
  rw [map_zero]
  ext u
  obtain ⟨p,z,hz,he⟩ := h (fun i ↦ (u i).1)
  have hc : p (chi : B) ≠ 0 := by
    intro h₀
    have h₁ := congrArg p chi.2.antipode_mul_cancel
    rw [map_mul, h₀, mul_zero, map_one] at h₁
    exact zero_ne_one h₁
  have hx := T.component_of_monomial (fun i ↦ lt_of_lt_of_le (by decide) (R.degrees i).1)
    (fun i ↦ (u i).2) p (fun i ↦ (u i).1)
    (fun i ↦ circleScale (u i).1 * z i) (fun i s ↦ by
      rw [M.plane_on,show R.circleIndex i true = R.plusAxis i from rfl, he]
      by_cases hs : (u i).1 = s
      · subst s; simp [circleScale]
      simp [hs]) v
  have hn : (∏ i, (circleScale (u i).1 * z i) ^ (R.l i + 2 * (u i).2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (mul_ne_zero (circleScale_ne _) (hz i))
  exact (mul_eq_zero.mp (hx.symm.trans (hv (toConv p) _))).resolve_left (mul_ne_zero hc hn)

include T M in
theorem positive_on_diagonal (p : Pts) (x : R.Axis → ℂ)
    (h : ∀ a, c p ((e) a) = x a • (e) a)
    (n : Fin R.r → ℕ) (v : X.V) :
    T.positiveComponent n (atPoint p X.coaction v) =
      ((∏ j ∈ R.odd, x (R.realAxis j)) *
        ∏ i, x (R.plusAxis i) ^ (R.l i + 2 * n i)) * T.positiveComponent n v := by
  have he (i : Fin R.r) (s : Bool) :
      (entry) p i true s = if true = s then x (R.plusAxis i) else 0 := by
    rw [M.plane_on, h]
    have ne : R.plusAxis i ≠ R.minusAxis i := fun h ↦ by cases h
    cases s <;> simp [circleScale,circleIndex,Pi.basisFun_apply,Pi.single_apply,ne]
  have hc : p (chi : B) = ∏ j ∈ R.odd, x (R.realAxis j) := by
    rw [M.line_on]
    simp only [h]
    simp [Pi.basisFun_apply]
  rw [← hc]
  exact T.component_of_monomial (fun i ↦ lt_of_lt_of_le (by decide) (R.degrees i).1)
    n p (fun _ ↦ true) (fun i ↦ x (R.plusAxis i)) he v

#print axioms same_compact_action
#print axioms separates_from_reflections
#print axioms positive_on_diagonal
end ClassicalFPP.SectionSix.IntegralDatum
