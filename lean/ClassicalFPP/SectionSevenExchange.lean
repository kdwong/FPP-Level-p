import ClassicalFPP.SectionSevenGrassmannian
import ClassicalFPP.CompactCasimirTransition
import Mathlib.Tactic.NoncommRing

/-! The exchange calculation in Lemma 7.4. The Leibniz identities
are on compact sections. The vertical part of the compact Casimir
commutes with functions of the underlying plane. -/

noncomputable section
open scoped Classical Matrix
open ClassicalFPP.SectionSeven.Grassmannian
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ClassicalFPP.SectionSeven

variable {K V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Infinitesimal rotations in a moving orthogonal frame. The point k
records the frame and Y k is the matrix of the same trace-free
symmetric endomorphism in that frame. -/
structure Frame (K V : Type*) [AddCommGroup V] [Module ℂ V] where
  Y : K → Mat
  symmetric : ∀ k, (Y k)ᵀ = Y k
  trace : ∀ k, (Y k).trace = 0
  mult : (K → ℂ) →ₗ[ℂ] Module.End ℂ V
  D : Pair → Module.End ℂ V
  vertical : Module.End ℂ V
  fixed : vertical * mult (height ∘ Y) = mult (height ∘ Y) * vertical
  first : ∀ a, D a * mult (height ∘ Y) - mult (height ∘ Y) * D a =
    mult (fun k ↦ height (tangent a (Y k)))
  second : ∀ a, D a * mult (fun k ↦ height (tangent a (Y k))) -
    mult (fun k ↦ height (tangent a (Y k))) * D a =
      mult (fun k ↦ height (tangent a (tangent a (Y k))))

namespace Frame
variable (G : Frame K V)

def M := G.mult (height ∘ G.Y)
def derivative (a : Pair) := G.mult (fun k ↦ height (tangent a (G.Y k)))
def N := ∑ a, G.derivative a * G.D a
def casimir := G.vertical - ∑ a, G.D a * G.D a

theorem double_commutator (a : Pair) :
    G.D a * G.D a * G.M - G.M * (G.D a * G.D a) =
      G.mult (fun k ↦ height (tangent a (tangent a (G.Y k)))) +
        (2 : ℂ) • (G.derivative a * G.D a) := by
  rw [← G.second, two_smul]
  change _ = G.D a * G.derivative a - G.derivative a * G.D a + _
  have he : G.D a * G.M - G.M * G.D a = G.derivative a := G.first a
  rw [← he]
  noncomm_ring

theorem commutator :
    (1 / 2 : ℂ) • (G.casimir.comp G.M - G.M.comp G.casimir) =
      (2 * 2 : ℂ) • G.M - (2 * (1 / 2) : ℂ) • G.N := by
  have lap : -(∑ a, G.mult (fun k ↦ height (tangent a (tangent a (G.Y k))))) =
      (8 : ℂ) • G.M := by
    rw [← map_sum, ← map_neg, M, ← map_smul]
    congr 1
    ext k
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    exact laplacian _ (G.trace k)
  have fix : G.vertical * G.M = G.M * G.vertical := G.fixed
  have he : G.casimir * G.M - G.M * G.casimir = (8 : ℂ) • G.M - (2 : ℂ) • G.N := by
    rw [casimir, sub_mul, mul_sub, fix, sub_sub_sub_cancel_left,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← neg_sub (_ * G.D _ * G.M), G.double_commutator]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, neg_add, lap, N]
    abel
  change (1 / 2 : ℂ) • (G.casimir * G.M - G.M * G.casimir) = _
  rw [he]
  module

/-- The horizontal derivative and the split trace of the Levi action.
In particular, the relative parameter is the difference x-y. -/
def differential (x y : ℂ) : Module.End ℂ V :=
  G.mult (fun k ↦ x * (G.Y k).toBlocks₁₁.trace +
    y * (G.Y k).toBlocks₂₂.trace + halfDensity (G.Y k)) -
  ∑ a : Pair, G.mult (fun k ↦ metric (rotation a) (compactPart (G.Y k))) * G.D a

theorem differential_eq (x y : ℂ) :
    G.differential x y = (x - y + 2) • G.M - (1 / 2 : ℂ) • G.N := by
  have h₁ : (fun k ↦ x * (G.Y k).toBlocks₁₁.trace +
      y * (G.Y k).toBlocks₂₂.trace + halfDensity (G.Y k)) =
      (x - y + 2) • (height ∘ G.Y) := funext fun k ↦ split_density _ (G.trace k) x y
  rw [differential, h₁, map_smul, M, N, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← Algebra.smul_mul_assoc, derivative, ← map_smul]
  congr 2
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, ← metric_gradient a _ (G.symmetric k)]
  ring

end Frame

def exchangeCasimir (A B : ℂ) := A * (A + 2) + B ^ 2

theorem exchange_difference (L k σ : ℂ) (hs : σ ^ 2 = 1) :
    (1 / 2 : ℂ) * (exchangeCasimir (L + 1) (σ * (k - 1)) -
      exchangeCasimir L (σ * k)) / 2 = (L - k + 2) / 2 := by
  unfold exchangeCasimir
  rw [mul_pow σ, mul_pow σ, hs]
  ring

/-- The projected action for either orientation of the second
plane. Trace-free fibre raising terms have zero projection. -/
theorem exchange_transition {U T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup T] [Module ℂ T] (G : Frame K V)
    (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] T) (L k σ x y : ℂ) (hs : σ ^ 2 = 1)
    (hu : G.casimir.comp i = exchangeCasimir L (σ * k) • i)
    (ht : p.comp G.casimir = exchangeCasimir (L + 1) (σ * (k - 1)) • p)
    (B : Module.End ℂ V) (hb : p.comp (B.comp i) = 0) :
    p.comp (((G.differential x y) + B).comp i) =
      (x - y + (L - k + 2) / 2) • p.comp (G.M.comp i) := by
  rw [LinearMap.add_comp, LinearMap.comp_add, hb, add_zero, G.differential_eq,
    compact_casimir_transition G.casimir G.M G.N i p (1 / 2) 2 (x - y) _ _
      G.commutator hu ht, exchange_difference L k σ hs]

end ClassicalFPP.SectionSeven
