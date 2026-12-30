import AlgebraicFPP.RelativeCochainScalar

/-! Evaluation of two successive coefficient morphisms on a cochain eigenvector. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000

namespace ClassicalFPP
open Representations
namespace LieCochain

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) {Y Y' : Representations.{u} P} (f : Y ⟶ Y')

local notation "e" => relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y

/-- If a return through a second coefficient acts by a scalar, it
acts by that scalar on each value of the corresponding exterior map. -/
theorem relative_return_eval (k : Y' ⟶ Y) (n : ℕ)
    (z : relativePairCochains H P Q hP hi hB hinc hder Y n)
    (c : ℂ)
    (hz : relativePairCoefficientMap H P Q hP hi hB hinc hder hQ k n
      (relativePairCoefficientMap H P Q hP hi hB hinc hder hQ f n z) = c • z)
    (w : (relativeExteriorGKModule H P Q hP hi hB hinc hder n).V) :
    linearMap k (linearMap f (((e n).symm z) w)) = c • (((e n).symm z) w) := by
  let W := relativeExteriorGKModule H P Q hP hi hB hinc hder n
  letI := W.coaction
  letI := Y.coaction
  let a := (e n).symm z
  have ha : e n a = z := (e n).apply_symm_apply _
  have h : (linearMap k).comp ((linearMap f).comp a.toLinearMap) = c • a.toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    choose x hx using fun i ↦ H.toSubmodule.mkQ_surjective (v i)
    have hv : (fun i ↦ H.toSubmodule.mkQ (x i)) = v := funext hx
    have he := relativePairCoefficientMap_apply H P Q hP hi hB hinc hder hQ k n
      (relativePairCoefficientMap H P Q hP hi hB hinc hder hQ f n z) x
    rw [hz,relativePairCoefficientMap_apply,← ha] at he
    change linearMap k (linearMap f (a (exteriorPower.ιMulti ℂ n v))) =
      c • a (exteriorPower.ιMulti ℂ n v)
    rw [← hv]
    exact he.symm
  exact LinearMap.congr_fun h w

end LieCochain

end ClassicalFPP
