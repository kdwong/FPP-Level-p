import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDominantFlags
import AlgebraicFPP.PlaneFaceOrder
import ClassicalFPP.SectionTenSubgroup

/-! Induction in stages from the zero Levi to the equal-exponent Levi. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {d : Grade r} {y : Fin r → ℝ}
  {D : NormalizedData P.pairCoordinates Q} {N : NormalizedData P.pairCoordinates M}

theorem face_strict (h : Dominant y d) (i j : Spaces r)
    (e : eigenvalue y i < eigenvalue y j) :
    eigenvalue (face y d) i < eigenvalue (face y d) j := by
  have ht := lt_of_dominant h i j e
  refine (h.face.relative i j ht).lt_of_ne ?_
  intro he
  rcases (face_eq y d i j).mp he with rfl|⟨hi,hj⟩
  · exact lt_irrefl _ e
  exact e.ne (hi.trans hj.symm)

theorem collect
    (R : IsFlag P u (F.H (face y d)) N)
    (S : IsFlag P v (F.H y) D) (hd : Dominant y d)
    (ha : (W.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W.incl.toLinearMap)
    {f : C →ₐc[ℂ] B} (e : f.comp v = u) :
    ∃ I : NormalizedData Q M, InnerFlag.Compatible N f I.parabolicData ∧
      Nonempty (FlagRefinement N D I) := by
  obtain ⟨I,hI⟩ := R.inner S (F.real _) (F.split _) (F.real _) (F.split _) e ha
  refine ⟨I,hI,R.refinement S (F.split y) e ha hI ?_
    ((F.axes _).positive_le (F.axes _) F.faithful (face_strict hd))⟩
  rw [R.parabolic,S.parabolic]
  exact (F.axes _).flags_le (F.axes _) F.faithful (face_strict hd)

theorem restrict_grouping (M : GKCoordinates B V) [hM : M.Presentation]
    (N₀ : (compactPair P u).adjoint.coact (F.H (face y d)) = F.H (face y d) ⊗ₜ[ℂ] (1:B)) :
    ∃ f : rationalStabilizerCoordinate P.adjoint (F.H y) →ₐc[ℂ] B,
      f.comp (rationalStabilizerRestriction P.adjoint (F.H y)) = u := by
  refine SectionTen.bialgebra_factor _ (rationalStabilizerRestriction_surjective P.adjoint (F.H y)) u ?_
  rw [rationalStabilizerRestriction_kernel]
  intro b hb
  change u b = 0
  apply hM.separates
  intro k
  rw [map_zero]
  have hx : atPoint (k.comp u.toAlgHom) P.adjoint (F.H (face y d)) = F.H (face y d) := by
    have hm := point_fixes P u (F.H (face y d)) N₀ k
    change LinearMap.tensorComponent k.toLinearMap
      (TensorProduct.map LinearMap.id u.toCoalgHom.toLinearMap (P.adjoint.coact _)) = _ at hm
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply] at hm
    exact hm
  have hk := F.fixed (x := face y d) (y := y) _ hx (by
    intro i j he
    rcases (face_eq y d i j).mp he with rfl | ⟨hi,hj⟩
    · rfl
    exact hi.trans hj.symm)
  exact ((rationalStabilizerIdeal_le_ker_iff_atPoint P.adjoint (F.H y) _).mpr hk) hb

#print axioms collect
#print axioms restrict_grouping
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
