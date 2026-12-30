import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixConjugateOpposite
import AlgebraicFPP.MatrixCartanFunctional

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

/-- Compact conjugation followed by reversal preserves the projection
modulo the left ideal of the strictly lower triangular algebra. The
formula is valid also on the walls of the Weyl chambers. -/
theorem reversed_character
    (π : (Z₀) →ₐ[ℂ] U (matrixDiagonalLie n)) (hπ : IsMatrixLowerCartanProjection n π)
    (F : U M →+* U M)
    (hf : ∀ X, F (ι₀ X) = ι₀ (compactConjugation n X))
    (hs : ∀ z, F (algebraMap ℂ (U M) z) = algebraMap ℂ (U M) (star z))
    (z z' : Z₀) (hz : z'.val = F z.val) (η : Fin n → ℂ) :
    star (matrixCartanEvaluation n η (π z')) =
      matrixCartanEvaluation n (fun i ↦ -star (η i.rev)) (π z) := by
  obtain ⟨f,h1,hw,hn⟩ := exists_matrix_coefficient n η
  let r := inc (Matrix.reindexLieEquiv (R := ℂ) (Fin.revPerm : Equiv.Perm (Fin n))).toLieHom
  let G : U M →+* U M := r.toRingHom.comp F
  have hG (X : M) : G (ι₀ X) = ι₀ (reversed n X) := by
    change r (F (ι₀ X)) = _
    rw [hf,TauCeti.UniversalEnvelopingAlgebra.map_ι]
    rfl
  have hGs (t : ℂ) (u : U M) : G (t • u) = star t • G u := by
    rw [Algebra.smul_def,map_mul]
    change r (F (algebraMap ℂ (U M) t)) * G u = _
    rw [hs,r.commutes,Algebra.smul_def]
  let f' : Module.Dual ℂ (U M) :=
    { toFun := fun u ↦ star (f (G u))
      map_add' := by intro u w; rw [map_add,map_add,star_add]
      map_smul' := by
        intro t u
        rw [hGs,map_smul,smul_eq_mul,star_mul,star_star,mul_comm]
        rfl }
  have h1' : f' 1 = 1 := by
    change star (f (G 1)) = 1
    rw [map_one,h1,star_one]
  have hw' (H : matrixDiagonalLie n) (u : U M) :
      f' (ι₀ H.val * u) = matrixRowWeight n (fun i ↦ -star (η i.rev)) H * f' u := by
    change star (f (G (ι₀ H.val * u))) = _ * star (f (G u))
    rw [map_mul,hG]
    change star (f (ι₀ (reversedDiagonal n H).val * G u)) = _
    rw [hw,reversed_weight,star_mul,star_star,mul_comm]
  have hn' (X : matrixLowerStrictLie n) (u : U M) : f' (ι₀ X.val * u) = 0 := by
    change star (f (G (ι₀ X.val * u))) = 0
    rw [map_mul,hG,hn ⟨_,reversed_lower n X⟩,star_zero]
  rw [← matrix_coefficient_on_center n η f h1 hw hn π hπ,
    ← matrix_coefficient_on_center n _ f' h1' hw' hn' π hπ]
  change star (f z'.val) = star (f (r (F z.val)))
  rw [← hz]
  exact congrArg (fun u ↦ star (f u)) (matrixPermutation_envelopingCenter_fixed n Fin.revPerm z').symm

end ComplexFactor

end ClassicalFPP.SectionNine
