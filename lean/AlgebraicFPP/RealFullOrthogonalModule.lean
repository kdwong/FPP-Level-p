import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionTwist
import AlgebraicFPP.RealCompactExtension
import AlgebraicFPP.RealRestrictionFibre
import ClassicalFPP.SectionNineOrthogonal

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (C : ReflectionPair (ambient P ha) R.pair)
local notation "E₀" => ambientPresentation P ha

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
  (X : HC.{0} (ambient P ha)) {μ : Fin N → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (L : BottomLayerCartan D Q)

include L in
/-- A simple module on the determinant-one subgroup determines a
simple module for the full pair having the specified nonnegative
lowest partition. This includes the case where the two signs of the
last orthogonal coordinate are distinct. -/
theorem full_orthogonal_module (M : Matrices D (m+1) odd)
    (hN : N = 2*(m+1) + odd.toNat) (hle : m+1 ≤ N)
    (hm : Admissible N μ) (hs : column μ 1 ≤ m+1)
    (hA : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (ht : T.det = C.cosets.det) (he : ExhaustiveLabels R T.label)
    (hb : OrthogonalRestriction R ha C M hle T.label)
    (hX : Simple X) (δ : CompactType A₀)
    (hd : δ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := E₀) X.obj))
    (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ))) :
    ∃ (Z : HC.{0} R.pair) (f : Representation.IntertwiningMap
        (Z.obj.compactAction.comp C.i) X.obj.compactAction),
      Simple Z ∧ (∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (C.p x) (f v)) ∧
      (Function.Bijective f ∨
        Function.Bijective fun v ↦ (f v,f (Z.obj.compactAction C.cosets.r v))) ∧
      (T.label μ).Occurs (inCoordinates R Z).coaction := by
  letI := ambientPresentation P ha
  letI := R
  obtain ⟨Z,f,hZ,hl,hf⟩ :=
    ReflectionPair.exists_simple (P := P.pairCoordinates) (R := E₀) C X hX
  have sur : Function.Surjective f := by
    rcases hf with h|h
    · exact h.2
    intro v
    obtain ⟨z,hz⟩ := h.2 (v,0)
    exact ⟨z,congrArg Prod.fst hz⟩
  obtain ⟨τ,hτ,ho,j,hj⟩ := exists_label_over R ha C X Z f δ hA he sur hd
  rcases restriction_fibre L M hN hle hm hτ hs δ hδ (hb τ hτ δ j hj) with e|e
  · subst τ
    exact ⟨Z,f,hZ,hl,hf,ho⟩
  subst τ
  have t := T.twist μ hm
  rw [ht] at t
  obtain ⟨Y,b,hY,hb',hs',ho'⟩ := ReflectionPair.change_sign (P := P.pairCoordinates)
    (R := E₀) C X Z hZ f hl hf t ((T.label _).occurs_iff_containsType (inCoordinates R Z) |>.mp ho)
  exact ⟨Y,b,hY,hb',hs',((T.label _).occurs_iff_containsType (inCoordinates R Y)).mpr ho'⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
