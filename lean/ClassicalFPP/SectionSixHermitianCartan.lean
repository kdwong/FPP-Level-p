import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCForms
import ClassicalFPP.LeviChamberHalfSum
import ClassicalFPP.PositiveCartanConjugateCharacter
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

/-! Hermiticity and the ordinary Harish-Chandra character of the Cartan twist. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3072
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
open private ClassicalFPP.BottomLayerCartan.thetaCartan_coe from ClassicalFPP.LeviChamberHalfSum

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

local notation "θ" => complexificationLieEquiv P.theta
local notation "𝔤" => ℂ ⊗[ℝ] g

/-- The character of the Cartan twist is obtained by composing the
unshifted parameter with the action on the Cartan. The half-sum stays
fixed since all full positive roots restrict positively. -/
theorem centralCharacter_cartan_twist (x : Dual ℂ Q.C.h) :
    (Q.C.centralCharacter x).comp (envelopingCenterMapOfLieEquiv (θ)) =
      Q.C.centralCharacter (x.comp C.thetaCartan) := by
  have hm : Q.C.h.map (θ).toLieHom = Q.C.h := by
    ext Y
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact (ClassicalFPP.BottomLayerCartan.thetaCartan_coe C ⟨Z, hZ⟩) ▸
        (C.thetaCartan ⟨Z, hZ⟩).property
    intro hY
    refine ⟨_, (C.thetaCartan ⟨Y, hY⟩).property, ?_⟩
    change (θ) (C.thetaCartan ⟨Y, hY⟩ : 𝔤) = Y
    rw [ClassicalFPP.BottomLayerCartan.thetaCartan_coe]
    exact parabolic_complexTheta_involutive (P := P) _
  let e := (θ).ofSubalgebras Q.C.h Q.C.h hm
  have he (T : Q.C.h) : e T = C.thetaCartan T :=
    Subtype.ext (ClassicalFPP.BottomLayerCartan.thetaCartan_coe C T).symm
  have hp : positiveRootSubalgebra Q.C.h (e Q.C.positiveElement) =
      positiveRootSubalgebra Q.C.h Q.C.positiveElement := by
    rw [positiveRootSubalgebra_eq_iff_root_signs]
    intro a
    rw [he]
    have h := C.thetaRootPerm_isPos_iff a
    rw [Q.C.rootBase_isPos_iff, Q.C.rootBase_isPos_iff] at h
    have heval : (C.thetaRootPerm a).1 Q.C.positiveElement =
        a.1 (C.thetaCartan Q.C.positiveElement) :=
      LinearMap.congr_fun (C.thetaRootPerm_weight a) _
    rwa [heval] at h
  refine PositiveCartan.centralCharacter_comp_centerMap_of_shiftedWeight Q.C Q.C
    (θ) e (fun _ ↦ rfl) ?_ _ x ?_
  · intro Y
    have hy : (Y.val : 𝔤) ∈ (positiveRootSubalgebra Q.C.h (e Q.C.positiveElement)).comap
        (θ).toLieHom := SetLike.le_def.mp (positiveRootSubalgebra_comap_of_complex_lieEquiv
          (θ) _ _ hm Q.C.positiveElement).le Y.property
    change (θ) Y.val ∈ positiveRootSubalgebra Q.C.h (e Q.C.positiveElement) at hy
    rwa [hp] at hy
  intro T
  rw [he, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
    show Q.C.rho (C.thetaCartan T) = Q.C.rho T from LinearMap.congr_fun C.rho_comp_thetaCartan T]

/-- Isomorphism with the Cartan twist fixes the central character, by
intertwining the action of every element of the enveloping algebra. -/
theorem cartan_twist_character_fixed {X : HC.{0} ρP.pair} (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (ht : ABPTV.IsIsomorphicToCartanTwist (P := P) ρP X) (x : Dual ℂ Q.C.h)
    (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x)) :
    Q.C.centralCharacter (x.comp C.thetaCartan) = Q.C.centralCharacter x := by
  obtain ⟨T, _, hT⟩ := ht
  let π := X.obj.lieAction.comp (θ).toLieHom
  have hi (Z : 𝔤) (v : X.obj.V) : T.toLinearMap (X.obj.lieAction Z v) = π Z (T.toLinearMap v) := by
    change T (X.obj.lieAction Z v) = X.obj.lieAction ((θ) Z) (T v)
    induction Z using TensorProduct.induction_on with
    | zero => simpa only [TensorProduct.tmul_zero, map_zero] using hT 0 v
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul c Y =>
      have hs : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul, complexificationLieEquiv_tmul, hT]
  have htχ : HasInfinitesimalCharacter π (Q.C.centralCharacter (x.comp C.thetaCartan)) := by
    rw [← centralCharacter_cartan_twist C x]
    exact HasInfinitesimalCharacter.comp_lieEquiv (θ) hx
  let _ : Nontrivial X.obj.V := hX.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  ext z
  apply smul_left_injective ℂ (show T.toLinearMap v ≠ 0 from fun h ↦ hv (T.injective (h.trans (map_zero T).symm)))
  dsimp only
  rw [← htχ z (T.toLinearMap v), ← SectionThree.intertwines_enveloping_lift
    X.obj.lieAction π T.toLinearMap hi, hx z v, map_smul]

/-- The form of Theorem 2.4 used in the odd--odd case. -/
theorem hermitian_central_character {X : HC.{0} ρP.pair}
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hΛ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x)) :
    Q.C.centralCharacter (x.comp C.thetaCartan) = Q.C.centralCharacter x :=
  cartan_twist_character_fixed C hX ((h24 X Q.C ((ABPTV.simple_iff_irreducible (P := P) ρP X).mpr hX) ⟨Λ, hΛ⟩).mpr ⟨H, hH⟩) x hx

end ClassicalFPP.SectionSix
