import AlgebraicFPP.CartanRotationDescent
import AlgebraicFPP.OrthogonalHalfTurn
import AlgebraicFPP.SignatureGraphAxes
import AlgebraicFPP.SignatureDefiningAction

/-! The adjoint and defining actions descend through the rotation quotient. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven IsotropicRescaling
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)


open TauCeti.Comodule WithConv ABPTV
local notation "E" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "A" => ℂ ⊗[ℝ] A₀

private theorem column_fixed [P.pairCoordinates.Presentation] [Nonempty (Fin a ⊕ Fin b)]
    (R : SpinTorus D (E)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : TauCeti.Comodule ℂ (A) V) (e : Basis (Idx) ℂ V)
    (hd : letI := d
          ∀ t, LinearMap.toMatrix e e (lieAction (B := A) V t) = ((φ) (P.inclusion t)).val) :
    ∀ v, atPoint R.z d v = v := by
  let := d
  suffices atPoint R.z d = LinearMap.id by rw [this]; exact fun _ ↦ rfl
  apply e.ext
  intro i
  apply R.on_integral d (e i) (fun j ↦ (signatureColumn ε δ j i : ℂ))
  · intro j
    apply e.repr.injective
    ext k
    have h := signature_axis_matrix P hθ D hD j
    rw [map_smul] at h
    change (2 : ℂ) • ((φ) ((E) j).val.val).val = _ at h
    rw [← P.compactTangentEquiv_inclusion ((E) j), ← hd] at h
    have he := congrFun (congrFun h k) i
    rw [Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply] at he
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [he]
    by_cases hki : k = i
    · subst k
      simp
    simp [hki]
  · exact fun j ↦ ⟨signatureColumn ε δ j i,rfl⟩

theorem signature_rotation_base [P.pairCoordinates.Presentation] [Nonempty (Fin a ⊕ Fin b)] (R : SpinTorus D (E))
    (hp : HasSignatureAction P) (K : CompactRealization A₀)
    (had : ∀ v, atPoint R.z P.adjoint v = v)
    {B : Type} [CommRing B] [HopfAlgebra ℝ B] (p : Inflation B A₀)
    (ker : ∀ k : WithConv ((A) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv R.z) :
    ∃ Q : CartanPair B (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)),
      P = p.upstairs Q ∧ HasSignatureAction Q := by
  obtain ⟨c,hc⟩ := p.descend_action K R.z ker P.adjoint had
  obtain ⟨Q,rfl⟩ := p.cartan_base P c hc
  obtain ⟨V,aV,mV,d,e,hd⟩ := hp
  obtain ⟨d₀,rfl⟩ := p.descend_action K R.z ker d
    (column_fixed (p.upstairs Q) hθ D hD R d e hd)
  refine ⟨Q,rfl,V,aV,mV,d₀,e,?_⟩
  intro t
  obtain ⟨u,rfl⟩ := p.tangent.surjective t
  refine Eq.trans ?_ (hd u)
  apply congrArg (LinearMap.toMatrix e e)
  apply LinearMap.ext
  intro v
  have ht := corestrict_coactComponent p.pullℂ.toCoalgHom d₀
    (tangentFunctional (A) u) v
  rw [p.differential] at ht
  exact ht.symm

end ClassicalFPP.SectionSix
