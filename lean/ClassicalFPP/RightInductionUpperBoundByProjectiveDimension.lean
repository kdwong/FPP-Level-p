import ClassicalFPP.RelativeInductionProjectiveDimension
import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.CompactFiniteHom
import ClassicalFPP.LieRestrictionCoinduction
import ClassicalFPP.ParabolicCompactRestrictionDimension

noncomputable section

set_option maxHeartbeats 750000

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (p k : LieSubalgebra ℂ g)
  {G : GKCoordinates A g} [G.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (Pp : GKCoordinates B p) [Pp.Presentation] (K : GKCoordinates A k) [K.Presentation] (M : GKCoordinates B k) [M.Presentation]
  (r : GKCoordinates.CompactRestriction G Q) (s : GKCoordinates.CompactRestriction K M)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hB : AlgebraicPointsSeparate B)
  (hG : EnvelopingCoaction.PreservesBracket G.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
  (hM : EnvelopingCoaction.PreservesBracket M.adjoint)
  (hPp : EnvelopingCoaction.PreservesBracket Pp.adjoint)
  (hpa : (p.incl.toLinearMap.rTensor B).comp Pp.adjoint.coact = Q.adjoint.coact.comp p.incl.toLinearMap)
  (hpi : p.incl.comp Pp.inclusion = Q.inclusion)
  (hga : (k.incl.toLinearMap.rTensor A).comp K.adjoint.coact = G.adjoint.coact.comp k.incl.toLinearMap)
  (hgi : k.incl.comp K.inclusion = G.inclusion)
  (hqa : (k.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp k.incl.toLinearMap)
  (hqi : k.incl.comp M.inclusion = Q.inclusion)
  (hGd : ∀ t x, LinearMap.tensorComponent (tangentFunctional A t) (G.adjoint.coact x) = ⁅G.inclusion t, x⁆)
  (hQd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Q.adjoint.coact x) = ⁅Q.inclusion t, x⁆)

local notation "Coind" => lieCoinductionFunctor p Q Pp hQ hpa hpi
local notation "Ind" => RationalInduction.lieInductionFunctor k Q M hQ hqa hqi hQd
local notation "Rp" => restrictLieFunctor p.incl hpi hpa
local notation "Rk" => restrictLieFunctor k.incl hqi hqa
local notation "J" => restrictLieFunctor k.incl hgi hga
local notation:max "Γ" n:arg => zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n
local notation:max "Γ₀" n:arg => zuckermanDerived hK hM s.coordinate.toCoalgHom.toLinearMap n

include hrs hB hK hM hPp hga hgi hGd in
/-- Upper-degree vanishing of the original derived compact change on
rational coinduction follows from a projective dimension bound on the
compact types induced to the ambient Lie algebra and restricted to the parabolic. -/
theorem zuckermanDerived_coinduced_isZero_above_projectiveDimension
    (hKfull : Function.Surjective K.inclusion) (hAred : IsLinearlyReductive.{u} A)
    (he : (Coind).PreservesEpimorphisms) (d n : ℕ) (hn : d < n)
    (hbound : ∀ (T : Representations.{u} K) [FiniteDimensional ℂ T.V],
      HasProjectiveDimensionLE ((restrictCompactFunctor s ⋙ (Ind) ⋙ (Rp)).obj T) d)
    (V : Representations.{u} Pp) : IsZero ((Γ n).obj ((Coind).obj V)) := by
  let a₁ := RationalInduction.lieInductionAdjunction k Q M hQ hqa hqi hQd
  let a₂ := lieCoinductionAdjunction p Q Pp hQ hpa hpi
  let a := a₁.comp a₂
  letI := a₂.right_adjoint_additive
  letI := a₂.isRightAdjoint
  letI := he
  letI : (Coind).PreservesHomology := (Coind).preservesHomology_of_preservesEpis_and_kernels
  letI : (Rk).PreservesHomology := RationalInduction.restrictLie_preservesHomology k Q M hQ hqa hqi hQd
  letI : ((Coind) ⋙ (Rk)).PreservesHomology := preservesHomology_comp (Coind) (Rk)
  letI : (Rp).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    letI := hf
    exact mono_of_injective _ (injective_of_mono f)
  letI := RationalInduction.lieInduction_preservesMonomorphisms k Q M hQ hqa hqi hQd
  letI : ((Coind) ⋙ (Rk)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  letI := enoughInjectives hPp
  letI := enoughInjectives hM
  letI : HasExt.{u} (Representations.{u} Pp) :=
    @hasExt_of_enoughInjectives (Representations.{u} Pp) _ _ (inferInstanceAs (LocallySmall.{u} _)) _
  letI : HasExt.{u} (Representations.{u} M) :=
    @hasExt_of_enoughInjectives (Representations.{u} M) _ _ (inferInstanceAs (LocallySmall.{u} _)) _
  let V₀ := ((Coind) ⋙ (Rk)).obj V
  let I := RightDerived.mapInjectiveResolution ((Coind) ⋙ (Rk)) (CategoryTheory.InjectiveResolution.of V)
  have hz : IsZero ((Γ₀ n).obj V₀) := by
    apply isZero_of_finiteCompactHom hKfull
    intro T _ f
    letI := projective_of_full_compact hKfull hAred T
    let e := zuckermanDerivedHomIso hK hM s T V₀ I n
    have h := injectiveExtCochains_rightAdjoint_isZero_above a
      ((restrictCompactFunctor s).obj T) V d n hn (hbound T)
    letI := ModuleCat.subsingleton_of_isZero (h.of_iso e)
    exact Subsingleton.elim f 0
  let E := (RationalInduction.zuckermanDerivedLieRestrictionIso k r s hrs hB
    hG hQ hga hqa hgi hqi hGd hQd hK hM n).app ((Coind).obj V)
  have hz₀ : IsZero ((J).obj ((Γ n).obj ((Coind).obj V))) := hz.of_iso E
  apply (IsZero.iff_id_eq_zero ((Γ n).obj ((Coind).obj V))).mpr
  apply hom_ext
  exact congrArg (linearMap (X := (J).obj ((Γ n).obj ((Coind).obj V)))
    (Y := (J).obj ((Γ n).obj ((Coind).obj V)))) ((IsZero.iff_id_eq_zero _).mp hz₀)

include hrs hB hK hM hPp hga hgi hqa hqi hGd hQd in
/-- The compact parabolic quotient bounds the right cohomological
degrees of normalized coinduction. Its Lie algebra and compact group
are the original compact intersection and its actual fine tangent. -/
theorem zuckermanDerived_coinduced_isZero_above_compactParabolicDimension
    [FiniteDimensional ℂ g]
    (hKfull : Function.Surjective K.inclusion) (hAred : IsLinearlyReductive.{u} A)
    (hBred : IsLinearlyReductive.{u} B) (he : (Coind).PreservesEpimorphisms)
    (L : GKCoordinates B (k.comap p.incl)) [L.Presentation]
    (hli : (k.comap p.incl).incl.comp L.inclusion = Pp.inclusion)
    (hla : ((k.comap p.incl).incl.toLinearMap.rTensor B).comp L.adjoint.coact =
      Pp.adjoint.coact.comp (k.comap p.incl).incl.toLinearMap)
    (H : LieSubalgebra ℂ (k.comap p.incl)) (K₀ : GKCoordinates B H) [K₀.Presentation]
    (h₀i : H.incl.comp K₀.inclusion = L.inclusion)
    (h₀a : (H.incl.toLinearMap.rTensor B).comp K₀.adjoint.coact =
      L.adjoint.coact.comp H.incl.toLinearMap)
    (h₀ : Function.Surjective K₀.inclusion)
    (n : ℕ) (hn : Module.finrank ℂ ((k.comap p.incl) ⧸ H.toSubmodule) < n)
    (V : Representations.{u} Pp) : IsZero ((Γ n).obj ((Coind).obj V)) := by
  refine zuckermanDerived_coinduced_isZero_above_projectiveDimension p k Pp K M r s hrs hB
    hG hQ hK hM hPp hpa hpi hga hgi hqa hqi hGd hQd hKfull hAred he _ n hn ?_ V
  intro T _
  let T₀ := (restrictCompactFunctor s).obj T
  letI : FiniteDimensional ℂ T₀.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  have hPd := GKCoordinates.subpair_adjoint_differential p.incl Subtype.val_injective hpi hpa hQd
  exact RationalInduction.hasProjectiveDimensionLE_parabolicRestrictionOfCompactInduction p k
    Pp M hQ hPp hpa hpi hqa hqi hQd hPd hB T₀ L hli hla H K₀ h₀i h₀a h₀ hBred

end ClassicalFPP.RationalCoinduction
