import ClassicalFPP.ParabolicCompactGradedInduction
import ClassicalFPP.LieSubpairCovariance
import ClassicalFPP.ExhaustiveStablePairFiltration

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Module

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (p k : LieSubalgebra ℂ g) {Q : GKCoordinates B g} [Q.Presentation] (Pp : GKCoordinates B p) [Pp.Presentation] (M : GKCoordinates B k) [M.Presentation]
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hPp : EnvelopingCoaction.PreservesBracket Pp.adjoint)
  (hpa : (p.incl.toLinearMap.rTensor B).comp Pp.adjoint.coact = Q.adjoint.coact.comp p.incl.toLinearMap)
  (hpi : p.incl.comp Pp.inclusion = Q.inclusion)
  (hka : (k.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp k.incl.toLinearMap)
  (hki : k.incl.comp M.inclusion = Q.inclusion)
  (hQd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Q.adjoint.coact x) =
    ⁅Q.inclusion t, x⁆)
  (hPd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Pp.adjoint.coact x) =
    ⁅Pp.inclusion t, x⁆)
  (hB : AlgebraicPointsSeparate B) (T : Representations.{u} M) [FiniteDimensional ℂ T.V]

local notation "X" => (lieInductionFunctor k Q M hQ hka hki hQd).obj T
local notation "Xₚ" => (restrictLieFunctor p.incl hpi hpa).obj X
local notation:max "Prev" n:arg => parabolicInducedPreviousStableSubmodule p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
local notation:max "F" n:arg => parabolicInducedFiltration p k T.action n
local notation:max "Y" n:arg => parabolicInducedGradedPair p k Pp M hQ hPp hpa hpi hka hki hQd hB T n

variable (L : GKCoordinates B (k.comap p.incl)) [L.Presentation]
  (hci : (k.comap p.incl).incl.comp L.inclusion = Pp.inclusion)
  (hca : ((k.comap p.incl).incl.toLinearMap.rTensor B).comp L.adjoint.coact = Pp.adjoint.coact.comp (k.comap p.incl).incl.toLinearMap)

include hB hPp hPd hci hca in
/-- Induction from the compact Lie algebra followed by restriction to
the parabolic has projective dimension at most the dimension of the
compact parabolic modulo the fine compact tangent Lie algebra. -/
theorem hasProjectiveDimensionLE_parabolicRestrictionOfCompactInduction
    (H : LieSubalgebra ℂ (k.comap p.incl)) (J : GKCoordinates B H) [J.Presentation]
    (hji : H.incl.comp J.inclusion = L.inclusion)
    (hja : (H.incl.toLinearMap.rTensor B).comp J.adjoint.coact = L.adjoint.coact.comp H.incl.toLinearMap)
    (hJ : Function.Surjective J.inclusion) (hred : IsLinearlyReductive.{u} B) :
    HasProjectiveDimensionLE Xₚ (Module.finrank ℂ ((k.comap p.incl) ⧸ H.toSubmodule)) := by
  classical
  let d := Module.finrank ℂ ((k.comap p.incl) ⧸ H.toSubmodule)
  letI := enoughInjectives hPp
  letI : HasExt.{u} (Representations.{u} Pp) :=
    @hasExt_of_enoughInjectives (Representations.{u} Pp) _ _ (inferInstanceAs (LocallySmall.{u} _)) _
  let hL := EnvelopingCoaction.preservesBracket_of_injective _ _ hPp (k.comap p.incl).incl Subtype.val_injective hca
  let hLd := GKCoordinates.subpair_adjoint_differential (k.comap p.incl).incl Subtype.val_injective hci hca hPd
  let Ind := lieInductionFunctor (k.comap p.incl) Pp L hPp hca hci hPd
  letI : Ind.Additive := lieInductionFunctor_additive (k.comap p.incl) Pp L hPp hca hci hPd
  letI := lieInduction_preservesHomology (k.comap p.incl) Pp L hPp hca hci hPd
  letI := lieInduction_preservesProjectiveObjects (k.comap p.incl) Pp L hPp hca hci hPd
  obtain ⟨A, hA⟩ := (k.comap p.incl).toSubmodule.exists_isCompl
  obtain ⟨V, hV⟩ := (p.toSubmodule ⊔ k.toSubmodule).exists_isCompl
  let bA := (Module.finBasis ℂ A).reindex (Equiv.ulift.{u}).symm
  let bV := (Module.finBasis ℂ V).reindex (Equiv.ulift.{u}).symm
  let bc := (Module.finBasis ℂ (k.comap p.incl)).reindex (Equiv.ulift.{u}).symm
  let bk := (Module.finBasis ℂ k).reindex (Equiv.ulift.{u}).symm
  obtain ⟨E, he, hdeg⟩ := exists_parabolicCompactTwoBlockPBW p k A hA.symm bA V hV.symm bV bk T.action
  have hy (n : ℕ) : HasProjectiveDimensionLE (Y n) d := by
    let W := parabolicInducedGradedCoefficient p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n
    letI : FiniteDimensional ℂ W.V :=
      finite_parabolicInducedGradedCoefficient p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca n
    letI : HasProjectiveDimensionLE (Ind.obj W) d :=
      LieCochain.hasProjectiveDimensionLE_of_relativeInduction H L J hL hja hB hji hLd hJ hred Ind W
    exact hasProjectiveDimensionLT_of_iso
      (parabolicInducedGradedIso p k Pp M hQ hPp hpa hpi hka hki hQd hB T L hci hca
        A hA.symm bA bc V bV E he hdeg hPd n) (d + 1)
  let S (n : ℕ) := Prev n
  have hS : letI := (Xₚ).coaction; Monotone fun n ↦ (S n).carrier.toSubmodule := by
    apply monotone_nat_of_le_succ
    intro n
    exact parabolicInducedPrevious_le p k Pp M hQ hPp hpa hpi hka hki hQd hB T n
  let i (n : ℕ) := StableSubmodule.inclusionMorphism (S n) (S (n + 1)) (hS n.le_succ)
  have hi (n : ℕ) : Mono (i n) :=
    mono_of_injective (i n) (Submodule.inclusion_injective (hS n.le_succ))
  have hcover (x : (Xₚ).V) : ∃ n, letI := (Xₚ).coaction; x ∈ (S n).carrier.toSubmodule := by
    letI := (Xₚ).coaction
    have hx : x ∈ ⨆ n, F n := by rw [iSup_parabolicInducedFiltration]; trivial
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed (parabolicInducedFiltration p k T.action)
      (parabolicInducedFiltration_mono p k T.action).directed_le).mp hx
    exact ⟨n + 1, hn⟩
  let C := stableFiltrationCocone Xₚ S hS
  have hC := stableFiltrationIsColimit hB Xₚ S hS hcover
  have hzero : IsZero (S 0).asGK := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (show x.val = 0 from x.property)
  have hbase : HasProjectiveDimensionLE (S 0).asGK d := by
    letI := hzero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 (d + 1) (Nat.zero_le _)
  have hcok (n : ℕ) : HasProjectiveDimensionLE (cokernel (i n)) d := by
    let e : cokernel (i n) ≅ Y n := IsColimit.coconePointUniqueUpToIso
      (cokernelIsCokernel (i n)) (cokernelProjection_isColimit (i n))
    letI := hy n
    exact hasProjectiveDimensionLT_of_iso e.symm (d + 1)
  exact hasProjectiveDimensionLE_of_sequence i hi C hC d hbase hcok

end ClassicalFPP.RationalInduction
