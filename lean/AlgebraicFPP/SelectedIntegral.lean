import SharedGK.Modules.Basic
import ClassicalFPP.PairCategory
import ClassicalFPP.SectionThreeIntegralNaturality
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open MeasureTheory CategoryTheory

set_option autoImplicit false
namespace ClassicalFPP.SectionThree

open ClassicalFPP.Representations

variable {R S l g : Type} [CommRing R] [CommRing S] [HopfAlgebra ℂ R]
    [HopfAlgebra ℂ S] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
    {L : GKCoordinates R l} [L.Presentation] {P : GKCoordinates S g} [P.Presentation]
    (F G : ClassicalFPP.Representations.{0} L ⥤ ClassicalFPP.Representations.{0} P)
    {Z U : ClassicalFPP.Representations.{0} L} (i : U ⟶ Z)

/-- Naturality in the coefficient in Lemma 3.10. A family of
evaluations separates the target. The integral is tested by scalar
linear functionals, so no completion of the algebraic module is needed. -/
theorem selected_integral
    {Ω K : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e : K → (G.obj Z).V →ₗ[ℂ] Z.V) (e' : K → (G.obj U).V →ₗ[ℂ] U.V)
    (hs : ∀ v, (∀ k, e k v = 0) → v = 0)
    (he : ∀ k v, e k (linearMap (G.map i) v) = linearMap i (e' k v))
    (A : ℂ → (F.obj Z).V →ₗ[ℂ] (G.obj Z).V)
    (B : ℂ → (F.obj U).V →ₗ[ℂ] (G.obj U).V)
    (kernel : ℝ → K → (F.obj U).V → Ω → U.V)
    (ha : ∀ s : ℝ, 0 < s → ∀ k v (φ : Module.Dual ℂ Z.V),
      φ (e k (A s (linearMap (F.map i) v))) = ∫ x, φ (linearMap i (kernel s k v x)) ∂μ)
    (hb : ∀ s : ℝ, 0 < s → ∀ k v (ψ : Module.Dual ℂ U.V),
      ψ (e' k (B s v)) = ∫ x, ψ (kernel s k v x) ∂μ)
    (hA : ∀ k v (φ : Module.Dual ℂ Z.V),
      MeromorphicOn (fun z ↦ φ (e k (A z (linearMap (F.map i) v)))) Set.univ)
    (hB : ∀ k v (ψ : Module.Dual ℂ U.V), MeromorphicOn (fun z ↦ ψ (e' k (B z v))) Set.univ)
    (z : ℂ) (a : F.obj Z ⟶ G.obj Z) (b : F.obj U ⟶ G.obj U)
    (ha₀ : A z = linearMap a) (hb₀ : B z = linearMap b)
    (hra : ∀ k v (φ : Module.Dual ℂ Z.V),
      ContinuousAt (fun w ↦ φ (e k (A w (linearMap (F.map i) v)))) z)
    (hrb : ∀ k v (ψ : Module.Dual ℂ U.V),
      ContinuousAt (fun w ↦ ψ (e' k (B w v))) z) :
    F.map i ≫ a = b ≫ G.map i := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply hs
  intro k
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  rw [map_sub, map_sub, sub_eq_zero]
  change φ (e k (linearMap a (linearMap (F.map i) v))) =
    φ (e k (linearMap (G.map i) (linearMap b v)))
  rw [he, ← ha₀, ← hb₀]
  let ψ := φ.comp (linearMap i)
  refine meromorphic_naturality_at_regular (linearMap (F.map i)) ψ
    (fun w ↦ φ.comp ((e k).comp (A w))) (fun w ↦ (e' k).comp (B w))
    (fun x ↦ hA k x φ) (fun x ↦ hB k x ψ) ?_ z v (hra k v φ) (hrb k v ψ)
  intro s hs x
  exact (ha s hs k x φ).trans (hb s hs k x ψ).symm

end ClassicalFPP.SectionThree
