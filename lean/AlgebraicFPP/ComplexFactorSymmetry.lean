import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianFactorShift
import ClassicalFPP.SectionFourMatrixParameterPermutation
import AlgebraicFPP.SymmetricExponents
import AlgebraicFPP.SphericalDifferentiation
import ClassicalFPP.GoodRangeUnitaryReflection

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
namespace ClassicalFPP.SectionNine
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplexFactor
variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z₀" => Subalgebra.center ℂ (U M)

open Langlands.HarishChandra ABPTV

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]

/-- In one complex general linear factor the infinitesimal character
of a spherical Hermitian module is invariant under negation. Here j is
the inclusion of one summand in the complexified Lie algebra. The
conjugate summand centralizes it, and the compact subalgebra contains
the graph of compact conjugation. -/
theorem symmetric_parameter (Γ : PairConjugation P)
    (j : M →ₗ⁅ℂ⁆ g)
    (hcomm : ∀ X Y, ⁅Γ.lie (j X),j Y⁆ = 0)
    (hk : ∀ X, j X + Γ.lie (j (compactConjugation n X)) ∈ R.pair.embedding.range)
    (J : HC.{0} R.pair) (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (v : J.obj.V) (hv : H.toForm v v ≠ 0) (hs : ∀ k, J.obj.compactAction k v = v)
    (π : (Z₀) →ₐ[ℂ] U (matrixDiagonalLie n)) (hπ : IsMatrixLowerCartanProjection n π)
    (Λ : Fin n → ℝ) (ho : Antitone Λ)
    (hχ : HasInfinitesimalCharacter (J.obj.lieAction.comp j)
      (matrixShiftedCartanCharacter n π (fun i ↦ Λ i))) :
    ∀ i, Λ i.rev = -Λ i := by
  let d := J.obj.lieAction
  have hv₀ : v ≠ 0 := by
    intro e
    apply hv
    rw [e,map_zero]
  have ha (X : M) : ∃ a : Module.End ℂ J.obj.V,
      a v = d (j X) v ∧ (∀ Y w, a (d (j Y) w) = d (j Y) (a w)) ∧
      ∀ x y, H.toForm (d (j (compactConjugation n X)) x) y = H.toForm x (a y) := by
    let u := Γ.lie (j (compactConjugation n X))
    refine ⟨-d u,?_,?_,fun x y ↦ H.lieInvariant _ x y⟩
    · obtain ⟨t,ht⟩ := hk X
      change R.pair.embedding t = j X + u at ht
      have ht' := fixed_lie_zero J.obj v hs t
      rw [ht,map_add,LinearMap.add_apply] at ht'
      exact (eq_neg_of_add_eq_zero_left ht').symm
    · intro Y w
      have e := congrArg d (hcomm (compactConjugation n X) Y)
      rw [LieHom.map_lie,map_zero] at e
      change d u * d (j Y) - d (j Y) * d u = 0 at e
      rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg]
      exact congrArg Neg.neg (LinearMap.congr_fun (sub_eq_zero.mp e) w)
  have he := hermitian_shift n (d.comp j) H.toForm v hv ha π hπ Λ hχ
  obtain ⟨σ,hσ⟩ := matrixShifted_parameter_permutation n (d.comp j) v hv₀
    _ _ π hπ hχ he
  apply symmetric_of_antitone Λ ho ((Fin.revPerm : Equiv.Perm (Fin n)).trans σ)
  intro i
  have e := hσ i.rev
  rw [Fin.rev_rev] at e
  exact_mod_cast e

end ComplexFactor

end ClassicalFPP.SectionNine
