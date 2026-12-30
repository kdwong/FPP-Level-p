import SharedGK.Modules.Basic
import ClassicalFPP.ExternalLinearDiscreteSeriesClassification
import ClassicalFPP.SectionFourCentralLinearLeviCoordinates
import ClassicalFPP.SectionFourCentralHalfRootResidualTau
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters
import ClassicalFPP.SectionFourCharacterTwistForms

/-! The actual compensated character on the same residual sign subgroup. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
  (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})

private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.leviPair.Presentation := J.leviPresentation
private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.cartanPair.Presentation := J.cartanPresentation

/-- The residual character of the prescribed fine representation is
unchanged by the actual SR--V determinant compensation. Its values satisfy
the exact full-compact hypothesis of the discrete-series classification. -/
theorem centralLinearLevi_hasLineCharacter_of_residual
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (coordinates : OrdinaryInduction.LinearLeviCoordinates (Fib) J.leviPair)
    (hmatrix : ∀ q, coordinates.matrix q = centralOrdinaryRealFiberCoefficient s hs q)
    (houter : J.data.outer.parabolicData.compact.coordinate =
      centralOriginalOrdinaryComplexRestriction s hs)
    (K : OrdinaryInduction.SRV.HalfRootData J) (gamma : Representations.{0} J.cartanPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (hsign : ∀ p : T →ₐ[ℂ] ℂ,
      (∀ q : Fin (n - s), q.val < s →
        (centralOrdinaryComplexFiberCoefficient s hs q).map
          (p.comp J.data.cartan.compact.coordinate.toAlgHom) = 1) →
      ∀ v : gamma.V, atPoint p gamma.coaction v =
        p (J.data.cartan.compact.coordinate (centralOrdinarySubsetSign s hs S : O)) • v) :
    J.HasLineCharacter (Fib) coordinates K gamma (centralOrdinarySubsetSign s hs S) := by
  intro p hp v
  have hpaired (q : Fin (n - s)) (hq : q.val < s) :
      (centralOrdinaryComplexFiberCoefficient s hs q).map
        (p.comp J.data.cartan.compact.coordinate.toAlgHom) = 1 := by
    let q' : OrdinaryInduction.LinearLeviPlaneIndices (Fib) :=
      ⟨q, (centralLinearLevi_plane_iff s hs q).mpr hq⟩
    have hm : (coordinates.matrix q).map
        (Algebra.TensorProduct.includeRight :
          centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] O) =
        centralOrdinaryComplexFiberCoefficient s hs q := by
      rw [hmatrix q]
      exact (centralOrdinaryComplexFiberCoefficient_baseChange s hs q).symm
    have he := congrArg
      (fun M : Matrix (Fib q) (Fib q) O ↦
        M.map (p.comp J.data.cartan.compact.coordinate.toAlgHom)) hm
    exact he.symm.trans (hp q')
  have htau := centralHalfRoot_tau_residual_point s hs hpos mu hmu hlen hform
    J houter K p hpaired
  exact (pairCharacterTwist_atPoint K.tau gamma p v).trans
    ((congrArg (fun z : ℂ ↦ z • atPoint p gamma.coaction v) htau).trans
      ((one_smul ℂ _).trans (hsign p hpaired v)))

end ClassicalFPP.SectionFour
