import AlgebraicFPP.Symplectic.ExteriorRadicalRange
import ClassicalFPP.ParabolicRationalNormalization

/-! The infinitesimal and rational determinant of the relative nilradical. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open SectionTen
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I g h C D₀ n l : Type}
  [CommRing C] [HopfAlgebra ℂ C] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing n] [LieAlgebra ℂ n] [LieRing l] [LieAlgebra ℂ l]
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℂ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] 
  {X : GKCoordinates C n} [X.Presentation] {L : GKCoordinates D₀ l} [L.Presentation]
  {N : RelativeNormalizedInductionData X L}
  {S : GKCoordinates (ℂ ⊗[ℝ] B) h} [D : S.Presentation]
  {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S
local notation "T" => productPairCoordinates Q.ambientPair S
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S Q.compactPairRestriction
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S)
local notation "Tl" => productPairCoordinates Q.leviPair S
local notation "j" => productParabolicEquiv Q.q (p₂)

namespace ExteriorRelative
variable (d : ExteriorRelative N Q S)

theorem radical_lie (x : Q.q) (y : (⊤ : LieSubalgebra ℂ h)) (v : Q.u) :
    d.radical (Q.radicalAction x v) =
      N.radical.action (d.parabolic ((j) (x,y))) (d.radical v) := by
  apply N.radical_injective
  rw [d.radical_val,N.radical_action,d.parabolic_val,d.radical_val,Q.radical_lie]
  have ht : d.lie ⁅(x.val,y.val),(v.val,0)⁆ =
      ⁅d.lie (x.val,y.val),d.lie (v.val,0)⁆ := d.lie.map_lie'
  rw [← ht]
  exact congrArg d.lie (Prod.ext rfl (lie_zero y.val).symm)

theorem radical_trace (x : Q.q) (y : (⊤ : LieSubalgebra ℂ h)) :
    LinearMap.trace ℂ N.radical.V (N.radical.action (d.parabolic ((j) (x,y)))) =
      LinearMap.trace ℂ Q.u (Q.radicalAction x) := by
  have hc : d.radical.conj (Q.radicalAction x) =
      N.radical.action (d.parabolic ((j) (x,y))) := by
    apply LinearMap.ext
    intro v
    change d.radical (Q.radicalAction x (d.radical.symm v)) = _
    rw [d.radical_lie x y,LinearEquiv.apply_symm_apply]
  rw [← hc,LinearMap.trace_conj']

theorem radical_point (p : (J) →ₐ[ℂ] ℂ) (v : Q.u) :
    d.radical (atPoint (p.comp (productCoordinateInl I B).toAlgHom) Q.radicalCoaction v) =
      atPoint (p.comp d.subgroup.toBialgHom.toAlgHom) N.radical.coaction (d.radical v) := by
  let k := p.comp (productCoordinateInl I B).toAlgHom
  let q := p.comp d.subgroup.toBialgHom.toAlgHom
  have h₁ := atPoint_natural k (c := Q.radicalCoaction) (d := Q.ambientPair.adjoint)
    Q.u.incl.toLinearMap Q.radical_adjoint v
  have h₂ := atPoint_natural q (c := N.radical.coaction) (d := N.ambientPair.adjoint)
    N.radicalEmbedding N.radical_adjoint (d.radical v)
  apply N.radical_injective
  rw [d.radical_val,← h₂,d.radical_val,← d.ambient.adjoint p,product_adjoint_atPoint]
  exact congrArg d.lie (Prod.ext h₁.symm (map_zero _).symm)

theorem determinant (p : (J) →ₐ[ℂ] ℂ) :
    (p.comp d.subgroup.toBialgHom.toAlgHom) (N.determinant.value : D₀) =
      (p.comp (productCoordinateInl I B).toAlgHom) Q.determinantCharacter := by
  let k := p.comp (productCoordinateInl I B).toAlgHom
  let q := p.comp d.subgroup.toBialgHom.toAlgHom
  have hc : d.radical.conj (atPoint k Q.radicalCoaction) = atPoint q N.radical.coaction := by
    apply LinearMap.ext
    intro v
    change d.radical (atPoint k Q.radicalCoaction (d.radical.symm v)) = _
    rw [d.radical_point p,LinearEquiv.apply_symm_apply]
  have he : (atPoint k Q.radicalCoaction).det = k Q.determinantCharacter := by
    unfold ProperThetaStableParabolic.determinantCharacter
    exact det_atPoint k Q.radicalCoaction
  have hf : (atPoint q N.radical.coaction).det = q (N.determinant.value : D₀) := by
    unfold RelativeNormalizedInductionData.determinant
    rw [pairDeterminantCharacter_one_value]
    letI := N.radical.coaction
    exact det_atPoint q N.radical.coaction
  exact hf.symm.trans ((congrArg (fun x : Module.End ℂ N.radical.V ↦ x.det) hc.symm).trans
    ((LinearMap.det_conj _ d.radical).trans he))

end ExteriorRelative
end ClassicalFPP.SectionFour
