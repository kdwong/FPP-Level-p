import SharedGK.AlgebraicActions
import SharedGK.CanonicalRight
import SharedGK.SubquotientCriterion

/-! Identification of a selected constituent with an irreducible induced object. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace Langlands.HarishChandra.GK
universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}

/-- A nonzero comparison onto a simple object exhibits it as a subquotient. -/
theorem IsSubquotient.of_nonzero {X Y : GK.{u} P} [Simple X]
    (f : Y ⟶ X) (hf : f ≠ 0) : X.IsSubquotient Y :=
  ⟨Y, 𝟙 Y, f, inferInstance, epi_of_nonzero_to_simple hf⟩

/-- A simple subquotient of a simple module is the whole module up to isomorphism. -/
theorem IsSubquotient.nonempty_iso {X Y : GK.{u} P} [Simple X] [Simple Y]
    (h : X.IsSubquotient Y) : Nonempty (X ≅ Y) := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  have hq' : q ≠ 0 := by
    intro e
    exact id_nonzero X ((cancel_epi q).mp (by rw [Category.comp_id, comp_zero, e]))
  have hi' : i ≠ 0 := by
    intro e
    have hz : 𝟙 S = 0 := (cancel_mono i).mp (by rw [Category.id_comp, zero_comp, e])
    exact hq' ((Category.id_comp q).symm.trans (by rw [hz, zero_comp]))
  have := isIso_of_mono_of_nonzero hi'
  let := Simple.of_iso (asIso i)
  have := isIso_of_epi_of_nonzero hq'
  exact ⟨(asIso q).symm ≪≫ asIso i⟩

end Langlands.HarishChandra.GK

namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hb : RationalComodule.IsLinearlyReductive.{0} B)

local notation "H" => ambient P ha
local notation "R" => ambientPresentation P ha
local notation "E" => ambientIdentity ha P
local notation "I" => induced Q ha hb

/-- The resolution and adjunction description in the range hypotheses
is equivalent to isomorphism with the actual right derived functor. -/
theorem isCohomologicallyInduced_iff (n : ℕ) (Z : GKModule.{0} Q.leviPair)
    (X : GKModule.{0} P.pairCoordinates) :
    Q.IsCohomologicallyInduced n Z X ↔ Nonempty ((E).functor.obj X ≅ I n Z) := by
  rw [Q.isCohomologicallyInduced_iff_nonempty_iso_right]
  let e := rightInductionIso Q ha hb n Z
  exact ⟨fun ⟨f⟩ ↦ ⟨(E).functor.mapIso f ≪≫ e⟩,
    fun ⟨f⟩ ↦ ⟨(E).functor.preimageIso (f ≪≫ e.symm)⟩⟩

/-- The same equivalence for an object of the common Harish-Chandra category. -/
theorem isCohomologicallyInduced_iff_hc (n : ℕ) (Z : GKModule.{0} Q.leviPair)
    (X : HC.{0} H) :
    Q.IsCohomologicallyInduced n Z
      (HarishChandraAction.fromJoint (P := P) R X.obj.toJointRepresentation
        (X.obj.isHC_iff.mp X.property)).toGKModule ↔ Nonempty (X.obj ≅ I n Z) := by
  rw [isCohomologicallyInduced_iff Q ha hb, GK.nonempty_iso_iff, GK.nonempty_iso_iff,
    ambient_joint]
  exact (congrArg (fun T ↦ JointRepresentation.IsIsomorphic T (I n Z).toJointRepresentation)
    (HarishChandraAction.fromJoint_joint (P := P) R X.obj.toJointRepresentation
      (X.obj.isHC_iff.mp X.property))).to_iff

/-- The good-range step in Lemmas 3.4 and 3.5 for the designated
Harish-Chandra module. Irreducibility of the induction is explicit. -/
theorem goodRange_of_simple_subquotient (Z : GKModule.{0} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h)
    (hZ : Z.IsHarishChandra)
    (hs : Simple ((leviIdentity Q hb).functor.obj Z))
    (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hpos : ∀ β, 0 < Q.shiftedPairing param β)
    (X : HC.{0} H) (hX : Simple X) (hM : Simple (I Q.degree Z))
    (hsub : X.obj.IsSubquotient (I Q.degree Z)) :
    let Y := HarishChandraAction.fromJoint (P := P) R X.obj.toJointRepresentation
      (X.obj.isHC_iff.mp X.property)
    Y.HasProperGoodRangeRealization ∧ Y.HasProperWeaklyGoodRangeRealization := by
  intro Y
  let := (HC.simple_iff X).mp hX
  have hi : Z.IsIrreducible := by
    rw [GK.simple_iff, levi_joint] at hs
    exact (Z.simple_iff (leviPresentation Q hb)).mpr hs
  have hm := (isCohomologicallyInduced_iff_hc Q ha hb Q.degree Z X).mpr hsub.nonempty_iso
  have h : Y.HasProperGoodRangeRealization :=
    ⟨B, inferInstance, inferInstance, Q, Z, param, hZ, hi, hχ, hpos, hm⟩
  exact ⟨h, h.weaklyGood⟩

end ClassicalFPP.ABPTV
