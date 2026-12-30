import AlgebraicFPP.Symplectic.OppositeIntegral
import ClassicalFPP.SectionThreeSelectedQuotientForm

/-! The invariant form on a simple image of an opposite intertwiner. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFive.QuaternionicRay

theorem surviving_vector {L D V W : Type} [Group L] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ξ : Representation ℂ L D) (α : Representation ℂ L V) (β : Representation ℂ L W)
    [IsSemisimpleRepresentation α] (p : α.IntertwiningMap β)
    (hp : Function.Surjective p) (hocc : ClassicalFPP.Occurs ξ β) :
    ∃ z : isotypic ξ α, p z.val ≠ 0 := by
  letI : IsSemisimpleModule (MonoidAlgebra ℂ L) α.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule α).mp inferInstance
  obtain ⟨f, hf⟩ := hocc
  obtain ⟨j, hj⟩ := IsSemisimpleModule.lifting_property
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ p) hp
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ f)
  let i := (Representation.IntertwiningMap.equivLinearMapAsModule ξ α).symm j
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! hz
    exact hf (Representation.IntertwiningMap.ext (LinearMap.ext hz))
  refine ⟨⟨i u, ⟨i ⊗ₜ[ℂ] u, rfl⟩⟩, ?_⟩
  have hpu : p (i u) = f u := LinearMap.congr_fun hj u
  exact fun h ↦ hu (hpu.symm.trans h)

theorem form_of_opposite_pairing {L C K D : Type} [LieRing L] [LieAlgebra ℝ L]
    [CommRing C] [HopfAlgebra ℂ C] [Group K]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    {P : GKCoordinates C (ℂ ⊗[ℝ] L)} [P.Presentation]
    (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv))
    (ξ : Representation ℂ K D) [IsIrreducible ξ]
    (p : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (hp : p.IsSymm) (hpos : ∀ x ≠ 0, 0 < (p x x).re)
    (hpinv : ∀ k x y, p (ξ k x) (ξ k y) = p x y)
    (X Z Q : Representations.{0} P)
    [IsSemisimpleRepresentation ((pointRepresentation X.coaction).comp ε)]
    (hm : Module.finrank ℂ (Representation.IntertwiningMap ξ
      ((pointRepresentation X.coaction).comp ε)) = 1)
    (hQ : Q.IsIrreducible)
    (hocc : ClassicalFPP.Occurs ξ ((pointRepresentation Q.coaction).comp ε))
    (hpair : Nonempty (OrdinaryKnappSteinOppositePairing P ε X Z))
    (himage : ∃ A : X ⟶ Z, Nonempty (Representations.intertwinerImage A ≅ Q)) :
    ∃ H : Q.V →ₗ⋆[ℂ] Q.V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ H.Nondegenerate ∧
      (∀ k z z', H (((pointRepresentation Q.coaction).comp ε) k z)
        (((pointRepresentation Q.coaction).comp ε) k z') = H z z') ∧
      ∀ C z z', H (lift ℂ Q.action C z) z' =
        H z (lift ℂ Q.action (complexEnvelopingAdjoint L C) z') := by
  obtain ⟨oppositePairing⟩ := hpair
  obtain ⟨A, ⟨e⟩⟩ := himage
  let qQ := Representations.intertwinerToImage A
  let qJ := qQ ≫ e.hom
  have heBij : Function.Bijective (Representations.linearMap e.hom) :=
    (Representations.forgetLinear.mapIso e).toLinearEquiv.bijective
  have hqJ : Function.Surjective (Representations.linearMap qJ) :=
    heBij.2.comp (Representations.intertwinerToImage_surjective A)
  have hkerJ : (Representations.linearMap A).ker = (Representations.linearMap qJ).ker := by
    dsimp only [qJ]
    rw [Representations.linearMap_comp,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr heBij.1)]
    exact (Representations.ker_intertwinerToImage A).symm
  let ρX := (pointRepresentation X.coaction).comp ε
  have hSurvives : ∃ z : isotypic ξ ρX, Representations.linearMap A z.val ≠ 0 := by
    refine (surviving_vector ξ ρX _ (Representations.restrictMorphism ε qJ)
      hqJ hocc).elim fun z hz ↦ ⟨z, ?_⟩
    intro hzero
    apply hz
    change Representations.linearMap qJ z.val = 0
    apply LinearMap.mem_ker.mp
    rw [← hkerJ]
    exact LinearMap.mem_ker.mpr hzero
  refine (SectionThree.prescribedQuotientForm_of_algebraic_lowest_normalization
      ε A qJ hqJ hkerJ ξ p hp hpos hpinv
      oppositePairing.mixed oppositePairing.separating
      oppositePairing.reference oppositePairing.reference_symmetric
      oppositePairing.compactEquiv oppositePairing.normalization
      (SectionThree.isSimpleModule_of_irreducible_pair Q ε hε hQ)
      (fun k Z z ↦ Representations.atPoint_action Q (ε k).ofConv Z z)
      oppositePairing.compact_invariant oppositePairing.real_invariant hm hSurvives).elim
        fun H hH ↦ ?_
  refine ⟨H, hH.1.1, hH.2.1, hH.1.2.1, ?_⟩
  exact sesquilinear_envelopingAdjoint_of_real_invariance
    Q.action Q.action H hH.1.2.2

end ClassicalFPP.SectionFive.QuaternionicRay
