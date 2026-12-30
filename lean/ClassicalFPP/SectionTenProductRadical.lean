import ClassicalFPP.SectionTenParabolicFactors
import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.ParabolicCompactHermitian

/-! The determinant character and its differential on the extended parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


open RationalComodule

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  {F : RealFactors R P S} {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)}
  {Q' : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B))}

local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "Tg" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "ιJ" => BialgEquiv.refl ℂ (J)

/-- Evaluation of the determinant line of a nilradical. -/
private theorem det_radical {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    (T : ProperThetaStableParabolic P C) (p : C →ₐ[ℂ] ℂ) :
    (atPoint p T.radicalCoaction).det = p T.determinantCharacter := by
  unfold ProperThetaStableParabolic.determinantCharacter
  exact det_atPoint p T.radicalCoaction

namespace ParabolicFactors
variable (a : ParabolicFactors F Q Q') (u : Identifies (A := ℂ ⊗[ℝ] (I ⊗[ℝ] B)) (B := ℂ ⊗[ℝ] (I ⊗[ℝ] B))
    (productPairCoordinates Q.ambientPair S.pairCoordinates) Q'.ambientPair
    (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] (I ⊗[ℝ] B))) F.e)


/-- The adjoint action of a parabolic element on the nilradical depends
only on the first component of that element. -/
theorem radical_lie (x : Q'.q) (v : Q'.u) :
    a.radicalEquiv (Q'.radicalAction x v) =
      Q.radicalAction (a.parabolicEquiv x).1 (a.radicalEquiv v) := by
  apply Subtype.ext
  change (F.e (Q'.radicalAction x v).val).1 = (Q.radicalAction _ _).val
  have ht (x y : N) : F.e ⁅x,y⁆ = ⁅F.e x,F.e y⁆ := F.e.map_lie'
  rw [Q'.radical_lie,ht,Q.radical_lie]
  rfl

theorem radical_trace (x : Q'.q) :
    LinearMap.trace ℂ Q'.u (Q'.radicalAction x) =
      LinearMap.trace ℂ Q.u (Q.radicalAction (a.parabolicEquiv x).1) := by
  let e := a.radicalEquiv.toLinearEquiv
  have hconj : e.conj (Q'.radicalAction x) = Q.radicalAction (a.parabolicEquiv x).1 := by
    apply LinearMap.ext
    intro v
    change a.radicalEquiv (Q'.radicalAction x (a.radicalEquiv.symm v)) = _
    rw [a.radical_lie,LieEquiv.apply_symm_apply]
  rw [← hconj,LinearMap.trace_conj']

include u in
theorem radical_point (p : (J) →ₐ[ℂ] ℂ) (v : Q'.u) :
    a.radicalEquiv (atPoint p Q'.radicalCoaction v) =
      atPoint (p.comp (productCoordinateInl I B).toAlgHom) Q.radicalCoaction
        (a.radicalEquiv v) := by
  let q := p.comp (productCoordinateInl I B).toAlgHom
  have ht (x : N) : F.e (atPoint p Q'.ambientPair.adjoint x) =
      atPoint p (Tg).adjoint (F.e x) := u.adjoint p x
  have h₁ := atPoint_natural p (c := Q'.radicalCoaction) (d := Q'.ambientPair.adjoint)
    Q'.u.incl.toLinearMap Q'.radical_adjoint v
  have h₂ := atPoint_natural q (c := Q.radicalCoaction) (d := Q.ambientPair.adjoint)
    Q.u.incl.toLinearMap Q.radical_adjoint (a.radicalEquiv v)
  apply Subtype.ext
  change (F.e (Q'.u.incl.toLinearMap (atPoint p Q'.radicalCoaction v))).1 =
    Q.u.incl.toLinearMap (atPoint q Q.radicalCoaction (a.radicalEquiv v))
  rw [← h₁,← h₂,ht,product_adjoint_atPoint]
  rfl

include a u in
theorem radical_determinant (p : (J) →ₐ[ℂ] ℂ) :
    p Q'.determinantCharacter =
      (p.comp (productCoordinateInl I B).toAlgHom) Q.determinantCharacter := by
  let q := p.comp (productCoordinateInl I B).toAlgHom
  let e := a.radicalEquiv.toLinearEquiv
  have hconj : e.toLinearMap ∘ₗ (atPoint p Q'.radicalCoaction) ∘ₗ e.symm.toLinearMap =
      atPoint q Q.radicalCoaction := by
    apply LinearMap.ext
    intro v
    change a.radicalEquiv (atPoint p Q'.radicalCoaction (a.radicalEquiv.symm v)) = _
    rw [a.radical_point u,LieEquiv.apply_symm_apply]
  have he : (atPoint p Q'.radicalCoaction).det = p Q'.determinantCharacter :=
    det_radical Q' p
  have hf : (atPoint q Q.radicalCoaction).det = q Q.determinantCharacter :=
    det_radical Q q
  change p Q'.determinantCharacter = q Q.determinantCharacter
  rw [← he,← hf,← hconj,LinearMap.det_conj]

end ParabolicFactors
end ClassicalFPP.SectionTen
