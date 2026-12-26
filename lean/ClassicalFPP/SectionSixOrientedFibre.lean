import ClassicalFPP.SectionSixMultiplicity
import ClassicalFPP.FirstLevel

/-! Compact restriction to the oriented discrete series of the plane factors. -/

noncomputable section

open Representation Module
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {z : ℂ}
  {K U V M : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K U} {σ : Representation ℂ K V}

/-- Compact coefficients in one orientation of the discrete series.
The translates through all components distinguish vectors. The point
of each complexified rotation torus corresponding to 2 distinguishes
all its integral weights. -/
structure OrientedFibre (R : IntegralDatum) (σ : Representation ℂ K V) where
  component : (Fin R.r → ℕ) → Dual ℂ V
  separates : ∀ v, (∀ k n, component n (σ k v) = 0) → v = 0
  torus : Fin R.r → K
  weights : ∀ i n v, component n (σ (torus i) v) =
    (2 : ℂ) ^ ((R.l i : ℤ) + 2 * (n i : ℤ)) * component n v
  sign : evenAxisSigns (Fin R.f) → K
  parity : ∀ s v, component 0 (σ (sign s) v) = axisCharacterScalar R.odd s * component 0 v

/-- Images of the column tensors in the harmonic quotient for the
small compact factor. At middle height the last identity specifies
one of its two signed constituents. -/
structure HarmonicColumns (F : R.OrientedFibre σ) (ρ : Representation ℂ K U) (z : ℂ) where
  vector : R.Tableau → U
  span : Submodule.span ℂ (Set.range vector) = ⊤
  rotations : ∀ i T, ρ (F.torus i) (vector T) = (2 : ℂ) ^ (T.planeWeight i) • vector T
  parity : ∀ (S : R.Subset) s, ρ (F.sign s) (vector (R.addPlanes S)) =
    axisCharacterScalar S.val s • vector (R.addPlanes S)
  middle : ∀ (hm : R.Mid) (S : R.Subset),
    middleHodgeCoefficient hm S • vector (R.addPlanes S) =
      z • vector (R.addPlanes (complementaryColumn S hm))

namespace HarmonicColumns
variable (F : R.OrientedFibre σ) (W : HarmonicColumns F ρ z)
  (E : M →ₗ[ℂ] U →ₗ[ℂ] V)
  (he : ∀ m k u, E m (ρ k u) = σ k (E m u))

private theorem power_injective : Function.Injective (fun n : ℤ ↦ (2 : ℂ) ^ n) := by
  intro i j hij
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using hij

include he in
/-- Plane saturation excludes every higher discrete-series weight
from compact Frobenius reciprocity, including simultaneous increases
on several planes. -/
theorem saturation (m : M) (T : R.Tableau) (n : Fin R.r → ℕ)
    (h : F.component n (E m (W.vector T)) ≠ 0) :
    n = 0 ∧ ∀ i, T.planeWeight i = (R.l i : ℤ) := by
  have hw (i : Fin R.r) : T.planeWeight i = (R.l i : ℤ) + 2 * (n i : ℤ) := by
    apply power_injective
    apply mul_right_cancel₀ h
    rw [← F.weights, ← he, W.rotations, map_smul, map_smul, smul_eq_mul]
  have hp : T.Prescribed := by
    intro i
    rw [hw]
    omega
  have hsat (i) := (T.plane_saturation hp i).2.2
  refine ⟨funext fun i ↦ ?_, hsat⟩
  change n i = 0
  have := hw i
  rw [hsat] at this
  omega

/-- The actual coefficient of the lowest oriented weight. -/
def bottom : M →ₗ[ℂ] R.Tableau → ℂ where
  toFun m T := F.component 0 (E m (W.vector T))
  map_add' m m' := by funext T; simp
  map_smul' c m := by funext T; simp

include he in
theorem bottom_injective (hi : Function.Injective E) :
    Function.Injective (bottom F W E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  apply hi
  rw [map_zero]
  have hn (n) : (F.component n).comp (E m) = 0 := by
    apply LinearMap.ext_on W.span
    rintro _ ⟨T, rfl⟩
    change F.component n (E m (W.vector T)) = 0
    by_contra h
    obtain ⟨rfl, _⟩ := saturation F W E he m T n h
    exact h (congrFun hm T)
  apply LinearMap.ext
  intro u
  apply F.separates
  intro k n
  rw [← he]
  exact LinearMap.congr_fun (hn n) _

/-- Compact reciprocity provides all the coefficient identities used
in the multiplicity calculation. The single oriented coefficient is
sufficient, regardless of the number of components. -/
def restriction (hi : Function.Injective E)
    (h : ∀ m k u, E m (ρ k u) = σ k (E m u)) :
    R.HarmonicRestriction z M ℂ where
  coefficient := bottom F W E
  faithful := bottom_injective F W E h hi
  rotations := fun i ↦ (R.l i : ℂ) • LinearMap.id
  bounds := by
    intro i k v hv heq
    have H : (R.l i : ℂ) = (k : ℂ) := mul_right_cancel₀ hv heq
    have H' : (R.l i : ℤ) = k := by exact_mod_cast H
    exact H'.le
  equivariant := by
    intro m T i
    by_cases hn : F.component 0 (E m (W.vector T)) = 0
    · change (R.l i : ℂ) • F.component 0 (E m (W.vector T)) = _ • F.component 0 (E m (W.vector T))
      rw [hn, smul_zero, smul_zero]
    rw [(saturation F W E h m T 0 hn).2 i, Int.cast_natCast]
    rfl
  extract := LinearMap.id
  lowest := fun _ _ hv ↦ hv
  signs := by
    intro m S s
    have h₀ := congrArg (F.component 0) (h m (F.sign s) (W.vector (R.addPlanes S)))
    rw [W.parity, map_smul, map_smul, F.parity, smul_eq_mul] at h₀
    exact h₀
  hodge := by
    intro m hm S
    have h₀ := congrArg ((F.component 0).comp (E m)) (W.middle hm S)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₀
    exact h₀

end HarmonicColumns
end ClassicalFPP.SectionSix.IntegralDatum
