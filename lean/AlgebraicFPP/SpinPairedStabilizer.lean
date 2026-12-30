import AlgebraicFPP.SpinPairedElement
import ClassicalFPP.RationalVectorStabilizerHopf

/-! All simultaneous signs belong to the compact centralizer of a
diagonal split element, including its disconnected components. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}
open RationalComodule

variable {A B V K : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Group K]
  (a : TauCeti.Comodule ℂ A V) (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
  {Ω : SpinPairMap n c K}
  (j : IntertwiningMap (Ω.large.tprod Ω.small)
    (((pointRepresentation a).comp κ).comp Ω.p))
  (e : Fin c ↪ Fin n) (x : Fin c → ℂ)

/-- The kernel of the compact restriction is the ideal of the
stabilizer of the split element. -/
theorem pairedSigns_lift (u : A →ₐc[ℂ] B) (hs : Function.Surjective u)
    (hu : RingHom.ker u.toAlgHom.toRingHom =
      rationalStabilizerIdeal a.coact (j (pairedElement e x))) (s : Signs c) :
    ∃ b : B →ₐ[ℂ] ℂ, (κ (Ω.p (Ω.lift e s))⁻¹).ofConv = b.comp u.toAlgHom := by
  let p := (κ (Ω.p (Ω.lift e s))⁻¹).ofConv
  have hk : RingHom.ker u.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom := by
    rw [hu,rationalStabilizerIdeal_le_ker_iff_atPoint]
    dsimp only [p]
    have he : atPoint (κ (Ω.p (Ω.lift e s))).ofConv a (j (pairedElement e x)) =
        j (pairedElement e x) := by
      refine (j.isIntertwining _ _ (Ω.lift e s) (pairedElement e x)).symm.trans ?_
      rw [Ω.tensor_apply,Ω.signs,pairedSigns_fix]
    let ρ := (pointRepresentation a).comp κ
    change ρ (Ω.p (Ω.lift e s)) (j (pairedElement e x)) = _ at he
    change ρ (Ω.p (Ω.lift e s))⁻¹ (j (pairedElement e x)) = _
    refine (congrArg (ρ (Ω.p (Ω.lift e s))⁻¹) he.symm).trans ?_
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  exact ⟨u.toAlgHom.liftOfSurjective hs p hk,(AlgHom.liftOfSurjective_comp _ hs p hk).symm⟩

theorem pairedSigns_stabilizer (s : Signs c) :
    ∃ b : rationalStabilizerCoordinate a (j (pairedElement e x)) →ₐ[ℂ] ℂ,
      (κ (Ω.p (Ω.lift e s))⁻¹).ofConv =
        b.comp (rationalStabilizerRestriction a (j (pairedElement e x))).toAlgHom :=
  pairedSigns_lift (Ω := Ω) a κ j e x _ (rationalStabilizerRestriction_surjective _ _)
    (rationalStabilizerRestriction_kernel _ _) s

end ClassicalFPP.SectionSeven.Axes
