import ClassicalFPP.CompactCohomologyExteriorCost
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.CompactBottomLayerRelativeGrading
import ClassicalFPP.ExteriorGradingSpectrum
import ClassicalFPP.MixedLieCochainAction
import ClassicalFPP.RationalCompactCompleteReducibility
import ClassicalFPP.FinitePairCentralCharacter
import ClassicalFPP.CompactRadicalLieComparison

noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.k
local notation "N" => Q.u.comap P.k.incl
local notation "L" => Q.l.comap P.k.incl
local notation "e" => Q.compactLeviTangentLieEquiv hC
local notation "H" => Q.compactLeviTangent hC
local notation "t" => C.tangent C.compactGrading
local notation "Pₗ" => Q.compactLeviTangentPair hC hB
local notation:max "J" Y:arg => Q.compactNilradicalComplexAtLevi hC hB Y

/-- In positive compact cohomological degree the highest grading of an
irreducible compact module is absent from compact nilradical cohomology. -/
theorem compactNilradicalCohomology_no_top_grading_of_pos
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (γ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ x : D.h, T.action (x : K) v = γ x • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : K) v = 0)
    (n : ℕ) (hn : 0 < n) :
    let Y := restrictCompact (Q.compactLiePairRestriction hC) T
    ∀ w : ((J Y).cohomology n).V,
      ((J Y).cohomology n).action ((e).symm (C.compactCartanIntoLevi C.compactGrading)) w =
        γ C.compactGrading • w → w = 0 := by
  trace "positive compact degree: entered proof"
  dsimp only
  classical
  let Y := restrictCompact (Q.compactLiePairRestriction hC) T
  let J₀ := J Y
  let U := (J₀).cycles n
  let V := (J₀).boundariesInCycles n
  let Z := (J₀).cohomology n
  let A := (e).symm (C.compactCartanIntoLevi C.compactGrading)
  let z := γ C.compactGrading
  have hA : (A : K) = Q.compactGradingElement := by
    apply Subtype.ext
    exact (C.include_eq C.compactGrading).symm.trans (congrArg Subtype.val C.grading_eq)
  have hAt : (Pₗ).inclusion t = A := by
    apply Subtype.ext
    change ((H).incl.comp (Pₗ).inclusion) t = (A : K)
    rw [hA, Q.compactLeviTangentPair_inclusion hC hB]
    apply Subtype.ext
    exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) t).trans
      C.ambient_inclusion_tangent_compactGrading
  let ev := Q.compactNilradicalCochainEval hC hB Y n
  letI : FiniteDimensional ℂ Y.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  letI : FiniteDimensional ℂ (⋀[ℂ]^n N) :=
    Module.Finite.of_basis ((Module.finBasis ℂ N).exteriorPower n)
  letI : FiniteDimensional ℂ ((J₀).term n).V := FiniteDimensional.of_injective
    (ev.trans exteriorPower.alternatingMapLinearEquiv).toLinearMap
    (ev.trans exteriorPower.alternatingMapLinearEquiv).injective
  letI : FiniteDimensional ℂ U.asGK.V :=
    FiniteDimensional.of_injective U.inclusion Subtype.val_injective
  letI := ((J₀).term n).coaction
  letI := U.asGK.coaction
  letI := Z.coaction
  let q : Hom ℂ B U.asGK.V Z.V := toComoduleHom V.projection_intertwines
  obtain ⟨s, hs⟩ := C.levi_isLinearlyReductive _ _ q V.carrier.carrier.mkQ_surjective
  intro w hw
  by_contra hne
  let u := U.inclusion (s w)
  have hu : u ≠ 0 := by
    intro he
    have he' : s w = 0 := Subtype.ext he
    exact hne ((hs w).symm.trans (by rw [he', map_zero]))
  have hact : ((J₀).term n).action A u = z • u := by
    have hsA : U.asGK.action A (s w) = s (Z.action A w) := by
      rw [← hAt, U.asGK.differential t, Z.differential t]
      exact RationalComodule.differential_natural t s w
    calc
      ((J₀).term n).action A u = U.inclusion (U.asGK.action A (s w)) :=
        (U.inclusion_intertwines.1 A (s w)).symm
      _ = U.inclusion (s (Z.action A w)) := congrArg U.inclusion hsA
      _ = z • u := by rw [hw, map_smul, map_smul]
  trace "positive compact degree: lifted scalar action"
  let F := exteriorPower.alternatingMapLinearEquiv (ev u)
  have hF : F ≠ 0 := fun h ↦ hu ((ev.trans exteriorPower.alternatingMapLinearEquiv).injective
    (h.trans (map_zero (ev.trans exteriorPower.alternatingMapLinearEquiv)).symm))
  obtain ⟨b₀, hb₀⟩ := C.exists_compactRadicalRootBasis
  let b := b₀.map Q.compactPositiveRadicalLieEquiv.toLinearEquiv
  have hb (i) (xₕ : D.h) :
      ⁅(C.includeCompact xₕ : 𝔤), (((b i : N) : K) : 𝔤)⁆ =
        i.val.1 xₕ • (((b i : N) : K) : 𝔤) := hb₀ i xₕ
  let ι := ↥(Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.1 C.compactGrading).re))
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let d := Q.compactLeviAdjointOnNilradical (C.compactCartanIntoLevi C.compactGrading)
  let a (i : ι) := i.val.1 C.compactGrading
  have hd (i : ι) : d (b i) = a i • b i := by
    apply Subtype.ext
    apply Subtype.ext
    change ((d (b i) : K) : 𝔤) = a i • ((b i : K) : 𝔤)
    rw [show ((d (b i) : N) : K) = ⁅(C.compactGrading : K), (b i : K)⁆ from
      Q.compactLeviAdjointOnNilradical_coe _ _]
    change ⁅((C.compactGrading : K) : 𝔤), ((b i : K) : 𝔤)⁆ =
      a i • ((b i : K) : 𝔤)
    rw [← C.include_eq C.compactGrading]
    exact hb i C.compactGrading
  trace "positive compact degree: diagonal radical basis"
  let B₀ := b.exteriorPower n
  obtain ⟨j, hj⟩ : ∃ j, F (B₀ j) ≠ 0 := by
    by_contra! he
    apply hF
    apply B₀.ext
    simpa only [LinearMap.zero_apply] using he
  let a' := ∑ i ∈ j.val, a i
  have ha' : 0 < a'.re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos
    · intro i _
      exact (Finset.mem_filter.mp i.property).2
    · exact Finset.card_pos.mp (j.property.symm ▸ hn)
  trace "positive compact degree: positive exterior eigenvalue"
  have hcoeff : Y.action (A : K) = Y.action Q.compactGradingElement :=
    congrArg Y.action hA
  have hrad : Q.compactLeviAdjointOnNilradical ((e) A) = d :=
    congrArg Q.compactLeviAdjointOnNilradical ((e).apply_symm_apply _)
  have hop : cochainAction (Y.action (A : K))
      (Q.compactLeviAdjointOnNilradical ((e) A)) n (ev u) =
      cochainAction (Y.action Q.compactGradingElement) d n (ev u) :=
    congrArg₂ (fun f : Module.End ℂ Y.V ↦ fun g : Module.End ℂ N ↦
      cochainAction f g n (ev u)) hcoeff hrad
  have he : z • ev u = cochainAction (Y.action Q.compactGradingElement) d n (ev u) :=
    ((ev.map_smul z u).symm.trans ((congrArg ev hact).symm.trans
      (Q.compactNilradicalCochainEval_action hC hB Y n A u))).trans hop
  trace "positive compact degree: scalar cochain action"
  have hEval : z • F (B₀ j) =
      Y.action Q.compactGradingElement (F (B₀ j)) - a' • F (B₀ j) := by
    calc
      z • F (B₀ j) =
          exteriorPower.alternatingMapLinearEquiv (z • ev u) (B₀ j) :=
        (LinearMap.congr_fun
          (exteriorPower.alternatingMapLinearEquiv.map_smul z (ev u)) (B₀ j)).symm
      _ = exteriorPower.alternatingMapLinearEquiv
          (cochainAction (Y.action Q.compactGradingElement) d n (ev u)) (B₀ j) :=
        congrArg (fun f : Cochain N Y.V n ↦
          exteriorPower.alternatingMapLinearEquiv f (B₀ j)) he
      _ = Y.action Q.compactGradingElement (F (B₀ j)) -
          F (exteriorAction d n (B₀ j)) :=
        cochainAction_exterior_apply (Y.action Q.compactGradingElement) d n (ev u) (B₀ j)
      _ = Y.action Q.compactGradingElement (F (B₀ j)) - F (a' • B₀ j) :=
        congrArg (fun q : ⋀[ℂ]^n N ↦ Y.action Q.compactGradingElement (F (B₀ j)) - F q)
          (exteriorAction_eigenbasis d b a hd n j)
      _ = Y.action Q.compactGradingElement (F (B₀ j)) - a' • F (B₀ j) :=
        congrArg (fun q : Y.V ↦ Y.action Q.compactGradingElement (F (B₀ j)) - q)
          (F.map_smul a' (B₀ j))
  trace "positive compact degree: exterior evaluation"
  have hEigen : F (B₀ j) ∈ (T.action Q.compactGradingElement).eigenspace (z + a') := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [add_smul]
    exact eq_add_of_sub_eq hEval.symm
  trace "positive compact degree: cochain eigenvector"
  obtain ⟨_, _, hupper⟩ := C.compactType_grading_of_highestWeight T hT γ v hv hcart hpos
  have hzlt : z.re < (z + a').re := by rw [Complex.add_re]; linarith
  exact hj ((Submodule.mem_bot ℂ).mp (hupper _ hzlt ▸ hEigen))

/-- In positive degree the compact nilradical cohomology of an irreducible
compact module has no highest weight dominant for the ambient compact chamber. -/
theorem compactNilradicalCohomology_no_dominant_highestWeight_of_pos
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (γ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ x : D.h, T.action (x : K) v = γ x • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : K) v = 0)
    (n : ℕ) (hn : 0 < n) (ν : C.Weight) (hν : C.compactDominant ν) :
    let Y := restrictCompact (Q.compactLiePairRestriction hC) T
    ∀ w : ((J Y).cohomology n).V,
      (∀ x : D.h, ((J Y).cohomology n).action ((e).symm (C.compactCartanIntoLevi x)) w =
        ν x • w) →
      (∀ x : L, (x : K) ∈ positiveRootSubalgebra D.h D.positiveElement →
        ((J Y).cohomology n).action ((e).symm x) w = 0) → w = 0 := by
  dsimp only
  let Y := restrictCompact (Q.compactLiePairRestriction hC) T
  intro w hw hwp
  by_contra hw₀
  have ht := P.compactType_lieIrreducible_of_connected hC T C.ambientConnected hT
  obtain ⟨χ, hχ⟩ := T.exists_centralCharacter_of_lieIrreducible ht
  obtain ⟨⟨s, hs⟩, hZ⟩ := C.compactNilradicalCohomology_highestWeight_orbit Y χ hχ
    n γ ν hv hw₀ hcart hpos hw hwp
  have hγ := C.compactHighest_coroot_nonneg T.action γ hv hcart hpos
  have he := C.compactDominant_eq_of_shiftedWeylOrbit γ ν s hs hZ hγ hν.2
  apply hw₀
  exact C.compactNilradicalCohomology_no_top_grading_of_pos T hT γ v hv hcart hpos n hn w
    (he.symm ▸ hw C.compactGrading)

end ClassicalFPP.BottomLayerCartan
