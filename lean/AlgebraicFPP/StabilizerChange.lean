import AlgebraicFPP.StabilizerPresentation
import AlgebraicFPP.Covering
import SharedGK.FullParabolic.FullParabolic

/-! A change of coordinates on the stabilizer of a grading leaves the inducing condition unchanged. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
set_option autoImplicit false

variable {A g I J : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing I] [HopfAlgebra ℂ I]
  [CommRing J] [HopfAlgebra ℂ J] [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P I)
  (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] J) (hs : Function.Surjective r)
  (hr : RingHom.ker r.toAlgHom.toRingHom =
    rationalStabilizerIdeal P.adjoint.coact (Q.grading : ℂ ⊗[ℝ] g))

theorem identity_quotient {K L : Type} [Group K] [LieRing L] [LieAlgebra ℂ L]
    (H : HarishChandraPair K L) :
    CentralQuotient (HarishChandraPair.CompactMap.identity H) where
  surjective := Function.surjective_id
  tangent := Function.surjective_id
  finite := by
    letI : Subsingleton (HarishChandraPair.CompactMap.identity H).hom.ker :=
      ⟨fun x y ↦ Subtype.ext ((show x.val = 1 from x.property).trans
        (show y.val = 1 from y.property).symm)⟩
    infer_instance
  central y k := by rw [show y.val = 1 from y.property,one_mul,mul_one]
  functions f _ := ⟨f,rfl⟩

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (X : HC.{0} (ambient P ha)) [Simple X]

/-- A second presentation of a Levi attached to the same grading gives the
same weakly good realization in the original ambient category. -/
theorem weaklyGoodAt_presentStabilizer (hi : IsLinearlyReductive.{0} I)
    (hw : WeaklyGoodAt ha X Q hi) :
    ∃ hj : IsLinearlyReductive.{0} J, WeaklyGoodAt ha X (presentStabilizer Q r hs hr) hj := by
  let Q' := presentStabilizer Q r hs hr
  have c := identity_quotient (ambient P ha)
  have hj := leviReductiveUp c Q Q' rfl hi
  have h : Correspond (HarishChandraPair.CompactMap.identity (ambient P ha)) Q Q' hi hj :=
    ⟨parabolicData_presentStabilizer Q r hs hr,leviCover c Q Q' rfl hi hj⟩
  refine ⟨hj,(weaklyGoodAt_cover _ Q Q' hi hj h X X ?_).mpr hw⟩
  exact GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.obj.V) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end ClassicalFPP.ABPTV
