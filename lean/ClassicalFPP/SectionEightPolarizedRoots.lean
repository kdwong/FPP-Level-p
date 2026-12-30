import ClassicalFPP.SectionEightPolarizedUnits
import AlgebraicFPP.CompactGramData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicSl2

/-! The compact roots and their normalized imaginary coroots. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {n : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "color" => side (n := n)

namespace PolarizedCoordinates
variable (E : PolarizedCoordinates P n)

attribute [local instance] cartan

theorem entries (a : E.torus.root) :
    ∃ i j : J, side i = side j ∧ i ≠ opposite j ∧ i ≠ j ∧
      a.val.toLinear = E.weight i - E.weight j := by
  have hd (T : E.torus) : (E.compact T.val).val = diagonal (fun i ↦ E.weight i T) := by
    simp_rw [E.weight_eq]
    exact E.diag T
  obtain ⟨i,j,hc,ho,hn,h⟩ := compactRoot_matrix_entries E.torus (opp) opposite_twice
    (color) E.compact E.compact_injective E.weight hd E.fixed a
  exact ⟨i,j,hc,ho,fun he ↦ hn (by rw [he,sub_self]),h⟩

theorem imaginary_triples : CompactFactor.ImaginaryTriples E.torus := by
  intro a
  obtain ⟨i,j,hc,ho,hij,ha⟩ := E.entries a
  let c := E.axis i - E.axis j
  have ho' : opposite i ≠ j := fun h ↦ ho (by rw [← h,opposite_twice])
  have he (T : E.torus) : a.val T = E.weight i T - E.weight j T :=
    LinearMap.congr_fun ha T
  refine ⟨c,E.unit i j hc,E.unit j i hc.symm,?_,?_,?_,?_,?_⟩
  · rw [he]
    simp only [c,map_sub,E.weight_axis,if_pos rfl,if_neg (opposite_ne i).symm,
      if_neg (opposite_ne j).symm,if_neg hij,if_neg hij.symm,if_neg ho,if_neg ho'.symm]
    norm_num
  · change σ ((E.axis i).val.val - (E.axis j).val.val) =
      -((E.axis i).val.val - (E.axis j).val.val)
    rw [map_sub,axis_val,axis_val,E.imaginary,E.imaginary,neg_sub_neg,neg_sub]
  · apply E.compact_injective
    change E.compact ⁅E.unit i j hc,E.unit j i hc.symm⁆ =
      E.compact ((E.axis i).val - (E.axis j).val)
    rw [E.compact.map_lie,map_sub,E.unit_image,E.unit_image,E.axis_image,E.axis_image]
    exact (isSl2Triple_orthogonalPairing_long (opp) opposite_twice i j hij
      (opposite_ne i) (opposite_ne j) ho').lie_e_f
  · intro T
    rw [he,E.unit_lie]
  intro T
  rw [he,neg_sub,E.unit_lie]

/-- An ordering of the first row gives a regular element of the compact Cartan. -/
theorem regular (T : E.torus) (ht : StrictAnti fun i ↦ (E.coords T i).re)
    (a : E.torus.root) : (a.val T).re ≠ 0 := by
  obtain ⟨i,j,hc,_,hij,ha⟩ := E.entries a
  have he : a.val T = E.weight i T - E.weight j T := LinearMap.congr_fun ha T
  rw [he,E.weight_eq,E.weight_eq,Complex.sub_re,sub_ne_zero]
  rcases i with i|i <;> rcases j with j|j
  · exact fun h ↦ hij (congrArg Sum.inl (ht.injective h))
  · cases hc
  · cases hc
  simp only [diagonalEntries,Sum.elim_inr,Pi.neg_apply,Complex.neg_re,ne_eq,
    neg_inj]
  exact fun h ↦ hij (congrArg Sum.inr (ht.injective h))

end PolarizedCoordinates

end ClassicalFPP.SectionEight
