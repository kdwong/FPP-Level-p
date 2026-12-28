import ClassicalFPP.LeviNilradicalCohomology
import ClassicalFPP.PairComplex
import ClassicalFPP.RationalCochainCoefficientChange
import ClassicalFPP.CompactTypeSubquotientTransfer
import ClassicalFPP.LieRestrictionInduction
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence

/-! The long exact sequence for the actual Levi modules on nilradical
cohomology, induced by a short exact sequence of ambient coefficients. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.Representations ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B)

local notation "J" X => Q.nilradicalComplexAtLevi hB X
local notation:max "E" X:arg => Q.nilradicalCochainEval hB X
local notation "W" => Q.radicalLeviModule hB
local notation "T" n => exteriorPowerModule hB W n
local notation "ρ" X => ((X).action.comp Q.u.incl).toLinearMap
local notation "adU" => (LieAlgebra.ad ℂ Q.u).toLinearMap

private local instance radExteriorFinite (n : ℕ) : FiniteDimensional ℂ (T n).V :=
  Module.Finite.of_basis ((Module.finBasis ℂ Q.u).exteriorPower n)

private abbrev leviRestrictionFunctor : Representations.{u} Q.ambientPair ⥤
    Representations.{u} Q.leviPair :=
  restrictLieFunctor Q.l.incl Q.levi_inclusion Q.levi_adjoint

private local instance leviRestrictionAdditive : Q.leviRestrictionFunctor.Additive where
  map_add {_ _} _ _ := hom_ext rfl

private abbrev termFunctor (n : ℕ) : Representations.{u} Q.ambientPair ⥤
    Representations.{u} Q.leviPair :=
  Q.leviRestrictionFunctor ⋙ tensorRight (finiteDualModule hB (T n)) hB

set_option backward.isDefEq.respectTransparency false in
theorem nilradicalTerm_map_eval {X Y : Representations.{u} Q.ambientPair}
    (f : X ⟶ Y) (n : ℕ) (z : ((J X).term n).V) :
    E Y n (linearMap ((Q.termFunctor hB n).map f) z) =
      (linearMap f).compAlternatingMap (E X n z) := by
  apply AlternatingMap.ext
  intro v
  change (exteriorPower.alternatingMapLinearEquiv.symm
    (tensorDualEval hB (T n) (Q.leviRestriction Y)
      (linearMap ((Q.termFunctor hB n).map f) z))) v =
    linearMap f ((exteriorPower.alternatingMapLinearEquiv.symm
      (tensorDualEval hB (T n) (Q.leviRestriction X) z)) v)
  simp only [exteriorPower.alternatingMapLinearEquiv_symm_apply]
  exact tensorDualEval_map hB (T n) (Q.leviRestrictionFunctor.map f) z
    (exteriorPower.ιMulti ℂ n v)

set_option backward.isDefEq.respectTransparency false in
/-- Nilradical cochains with the Levi action are functorial in the
ambient pair coefficient. -/
def nilradicalComplexAtLeviFunctor : Representations.{u} Q.ambientPair ⥤
    CochainComplex (Representations.{u} Q.leviPair) ℕ where
  obj X := (J X).toCategorical
  map {X Y} f :=
    { f := fun n ↦ (Q.termFunctor hB n).map f
      comm' := by
        intro n m hnm
        change n + 1 = m at hnm
        subst m
        rw [Cochain.toCategorical_d, Cochain.toCategorical_d]
        apply hom_ext
        apply LinearMap.ext
        intro z
        apply (E Y (n + 1)).injective
        change E Y (n + 1) ((J Y).d n (linearMap ((Q.termFunctor hB n).map f) z)) =
          E Y (n + 1) (linearMap ((Q.termFunctor hB (n + 1)).map f) ((J X).d n z))
        have h₀ := Q.nilradicalTerm_map_eval hB f n z
        have h₁ := Q.nilradicalTerm_map_eval hB f (n + 1) ((J X).d n z)
        have hcomm := differential_postcompose (ρ X) (ρ Y) adU
          (fun x y ↦ (lie_skew y x).symm) (linearMap f)
          (fun x v ↦ (morphism_intertwines f).1 (Q.u.incl x) v) n (E X n z)
        calc
          _ = differential (ρ Y) adU n
              (E Y n (linearMap ((Q.termFunctor hB n).map f) z)) :=
            Q.nilradicalCochainEval_d hB Y n _
          _ = differential (ρ Y) adU n ((linearMap f).compAlternatingMap (E X n z)) :=
            congrArg (fun w ↦ differential (ρ Y) adU n w) h₀
          _ = (linearMap f).compAlternatingMap (differential (ρ X) adU n (E X n z)) :=
            hcomm.symm
          _ = (linearMap f).compAlternatingMap (E X (n + 1) ((J X).d n z)) :=
            congrArg (fun w ↦ (linearMap f).compAlternatingMap w)
              (Q.nilradicalCochainEval_d hB X n z).symm
          _ = _ := h₁.symm }
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (Q.termFunctor hB n).map_id X
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (Q.termFunctor hB n).map_comp f g

local notation "F" => Q.nilradicalComplexAtLeviFunctor hB

instance : (F).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.hom_ext
    intro n
    letI : (Q.termFunctor hB n).Additive := by
      unfold termFunctor
      infer_instance
    exact (Q.termFunctor hB n).map_add

set_option backward.isDefEq.respectTransparency false in
/-- A short exact sequence of ambient coefficients yields a short exact
sequence of the actual complexes of Levi joint modules. -/
theorem nilradicalComplexAtLeviFunctor_shortExact
    (S : ShortComplex (Representations.{u} Q.ambientPair)) (hS : S.ShortExact) :
    (S.map (F)).ShortExact := by
  haveI : Mono S.f := hS.mono_f
  haveI : Epi S.g := hS.epi_g
  have hi := injective_of_mono S.f
  have hp := surjective_of_epi S.g
  have hex := LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range S).mp hS.exact).symm
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let Sₙ := (S.map (F)).map (HomologicalComplex.eval _ _ n)
  let i := linearMap Sₙ.f
  let p := linearMap Sₙ.g
  have hI (v : ((J S.X₁).term n).V) :
      E S.X₂ n (i v) = (linearMap S.f).compAlternatingMap (E S.X₁ n v) :=
    Q.nilradicalTerm_map_eval hB S.f n v
  have hP (v : ((J S.X₂).term n).V) :
      E S.X₃ n (p v) = (linearMap S.g).compAlternatingMap (E S.X₂ n v) :=
    Q.nilradicalTerm_map_eval hB S.g n v
  have hinj : Function.Injective i := by
    intro v w he
    apply (E S.X₁ n).injective
    apply cochainPostcompose_injective (linearMap S.f) hi n
    exact (hI v).symm.trans ((congrArg (E S.X₂ n) he).trans (hI w))
  have hsurj : Function.Surjective p := by
    intro v
    obtain ⟨w, hw⟩ := cochainPostcompose_surjective (linearMap S.g) hp n (E S.X₃ n v)
    refine ⟨(E S.X₂ n).symm w, (E S.X₃ n).injective ?_⟩
    exact (hP _).trans
      ((congrArg (fun z ↦ (linearMap S.g).compAlternatingMap z)
        ((E S.X₂ n).apply_symm_apply w)).trans hw)
  refine ShortComplex.ShortExact.mk' ?_ (mono_of_injective Sₙ.f hinj) (epi_of_surjective Sₙ.g hsurj)
  apply shortComplex_exact_of_range
  apply le_antisymm (LinearMap.range_le_ker_iff.mpr (congrArg linearMap Sₙ.zero))
  intro v hv
  have h := cochainPostcompose_exact (N := Q.u) (linearMap S.f) (linearMap S.g) hi hex n
  have hv' : (linearMap S.g).compAlternatingMap (E S.X₂ n v) = 0 := by
    have hpv : p v = 0 := LinearMap.mem_ker.mp hv
    exact (hP v).symm.trans ((congrArg (E S.X₃ n) hpv).trans (map_zero _))
  obtain ⟨w, hw⟩ := (h (E S.X₂ n v)).mp hv'
  refine ⟨(E S.X₁ n).symm w, (E S.X₂ n).injective ?_⟩
  exact (hI _).trans
    ((congrArg (fun z ↦ (linearMap S.f).compAlternatingMap z)
      ((E S.X₁ n).apply_symm_apply w)).trans hw)

local notation "Res" => restrictCompactFunctor Q.compactPairRestriction
local notation "C" => (Res) ⋙ (F)

private theorem restrictCompact_shortExact
    (S : ShortComplex (Representations.{u} P.pairCoordinates)) (hS : S.ShortExact) :
    (S.map (Res)).ShortExact := by
  haveI : Mono S.f := hS.mono_f
  haveI : Epi S.g := hS.epi_g
  exact ShortComplex.ShortExact.mk'
    (shortComplex_exact_of_range _ ((shortComplex_exact_iff_range S).mp hS.exact))
    (mono_of_injective _ (injective_of_mono S.f)) (epi_of_surjective _ (surjective_of_epi S.g))

/-- Nilradical cochains preserve short exact sequences before compact restriction. -/
theorem nilradicalComplexFunctor_shortExact
    (S : ShortComplex (Representations.{u} P.pairCoordinates)) (hS : S.ShortExact) :
    (S.map (C)).ShortExact :=
  Q.nilradicalComplexAtLeviFunctor_shortExact hB (S.map (Res))
    (Q.restrictCompact_shortExact S hS)

set_option maxHeartbeats 670000 in
/-- At every exterior degree, nilradical cochains before compact
restriction preserve homology of complexes in the coefficient. -/
theorem nilradicalComplexFunctor_eval_preservesHomology (n : ℕ) :
    ((C) ⋙ HomologicalComplex.eval _ _ n).PreservesHomology := by
  let G := (C) ⋙ HomologicalComplex.eval _ _ n
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply shortComplex_exact_of_range
  apply le_antisymm (LinearMap.range_le_ker_iff.mpr (congrArg linearMap (S.map G).zero))
  intro z hz
  let f := linearMap S.f
  let g := linearMap S.g
  let i := f.range.subtype
  let p := f.rangeRestrict
  have hi : Function.Injective i := Subtype.val_injective
  have hR : Function.Exact i g := LinearMap.exact_iff.mpr (by
    rw [Submodule.range_subtype]
    exact ((shortComplex_exact_iff_range S).mp hS).symm)
  have hsurj : Function.Surjective p := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  change linearMap (((C).map S.g).f n) z = 0 at hz
  have hz' : g.compAlternatingMap (E ((Res).obj S.X₂) n z) = 0 := by
    have he := Q.nilradicalTerm_map_eval hB ((Res).map S.g) n z
    change E ((Res).obj S.X₃) n (linearMap (((C).map S.g).f n) z) =
      g.compAlternatingMap (E ((Res).obj S.X₂) n z) at he
    let e₃ := E ((Res).obj S.X₃) n
    exact he.symm.trans ((congrArg (fun v ↦ e₃ v) hz).trans e₃.map_zero)
  obtain ⟨w, hw⟩ := (cochainPostcompose_exact (N := Q.u) i g hi hR n
    (E ((Res).obj S.X₂) n z)).mp hz'
  obtain ⟨x, hx⟩ := cochainPostcompose_surjective p hsurj n w
  refine ⟨(E ((Res).obj S.X₁) n).symm x, (E ((Res).obj S.X₂) n).injective ?_⟩
  change E ((Res).obj S.X₂) n
    (linearMap ((Q.termFunctor hB n).map ((Res).map S.f)) ((E ((Res).obj S.X₁) n).symm x)) = _
  have he := Q.nilradicalTerm_map_eval hB ((Res).map S.f) n ((E ((Res).obj S.X₁) n).symm x)
  refine he.trans ((congrArg (fun v ↦ f.compAlternatingMap v)
    ((E ((Res).obj S.X₁) n).apply_symm_apply x)).trans ?_)
  change i.compAlternatingMap (p.compAlternatingMap x) = _
  exact (congrArg (fun v ↦ i.compAlternatingMap v) hx).trans hw

/-- The nilradical cohomology functor on ambient Harish-Chandra pairs. -/
def nilradicalCohomologyFunctor (n : ℕ) : Representations.{u} P.pairCoordinates ⥤
    Representations.{u} Q.leviPair :=
  (C) ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- This functor gives the Levi module on nilradical cohomology used
in the lowest-type correspondence. -/
theorem nilradicalCohomologyFunctor_obj_iso
    (X : Representations.{u} P.pairCoordinates) (n : ℕ) :
    Nonempty (Q.nilradicalCohomology hB X n ≅ (Q.nilradicalCohomologyFunctor hB n).obj X) :=
  (J (restrictCompact Q.compactPairRestriction X)).nonempty_iso_of_isCohomology
    ((J (restrictCompact Q.compactPairRestriction X)).isCohomology_cohomology n)

/-- For an exact coefficient sequence, vanishing of the adjacent
cokernel cohomology implies injectivity of the first cohomology map. -/
theorem nilradicalCohomologyFunctor_map_mono_of_isZero
    (S : ShortComplex (Representations.{u} P.pairCoordinates)) (hS : S.ShortExact)
    (n : ℕ) (hz : IsZero ((Q.nilradicalCohomologyFunctor hB n).obj S.X₃)) :
    Mono ((Q.nilradicalCohomologyFunctor hB (n + 1)).map S.f) := by
  let h := Q.nilradicalComplexFunctor_shortExact hB S hS
  have hn : (ComplexShape.up ℕ).Rel n (n + 1) := rfl
  exact ((h.homology_exact₁ n (n + 1) hn).mono_g_iff).mpr (hz.eq_of_src _ _)

/-- For an exact coefficient sequence, vanishing of the adjacent
kernel cohomology implies surjectivity of the second cohomology map. -/
theorem nilradicalCohomologyFunctor_map_epi_of_isZero
    (S : ShortComplex (Representations.{u} P.pairCoordinates)) (hS : S.ShortExact)
    (n : ℕ) (hz : IsZero ((Q.nilradicalCohomologyFunctor hB (n + 1)).obj S.X₁)) :
    Epi ((Q.nilradicalCohomologyFunctor hB n).map S.g) := by
  let h := Q.nilradicalComplexFunctor_shortExact hB S hS
  have hn : (ComplexShape.up ℕ).Rel n (n + 1) := rfl
  exact ((h.homology_exact₃ n (n + 1) hn).epi_f_iff).mpr (hz.eq_of_tgt _ _)

local notation "H" n => Q.nilradicalCohomologyFunctor hB n

/-- Passage to a selected subquotient retains an irreducible Levi
subquotient detected by a finite-dimensional compact coefficient when
its multiplicity vanishes in the cohomology of the two obstructions. -/
theorem nilradicalSubquotient_transfer
    {U : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [cU : TauCeti.Comodule ℂ B U] (hred : IsLinearlyReductive.{u} B)
    {S₀ Y X : Representations.{u} P.pairCoordinates}
    (i : S₀ ⟶ Y) (p : S₀ ⟶ X) (hi : Function.Injective (linearMap i))
    (hp : Function.Surjective (linearMap p)) (n : ℕ)
    (hc : letI := ((H n).obj (linearImage i).quotientGK).coaction
      ∀ t : TauCeti.Comodule.Hom ℂ B U ((H n).obj (linearImage i).quotientGK).V, t = 0)
    (hk : letI := ((H n).obj (linearKernel p).asGK).coaction
      ∀ t : TauCeti.Comodule.Hom ℂ B U ((H n).obj (linearKernel p).asGK).V, t = 0)
    {L : Representations.{u} Q.leviPair} (hL : L.IsIrreducible)
    (hT : letI := L.coaction; ∃ t : TauCeti.Comodule.Hom ℂ B U L.V, t ≠ 0)
    (hsub : Representations.IsSubquotient L (Q.nilradicalCohomology hB Y n)) :
    Representations.IsSubquotient L (Q.nilradicalCohomology hB X n) := by
  let Si := ShortComplex.mk i (cokernelProjection i) (comp_cokernelProjection i)
  let Sp := ShortComplex.mk (kernelInclusion p) p (kernelInclusion_comp p)
  have hSi : Si.ShortExact :=
    ShortComplex.ShortExact.mk' (shortComplex_exact_of_range Si (ker_cokernelProjection i).symm)
      (mono_of_injective i hi) (epi_of_surjective _ (cokernelProjection_surjective i))
  have hSp : Sp.ShortExact :=
    ShortComplex.ShortExact.mk' (shortComplex_exact_of_range Sp (range_kernelInclusion p))
      (mono_of_injective _ (kernelInclusion_injective p)) (epi_of_surjective p hp)
  obtain ⟨eY⟩ := Q.nilradicalCohomologyFunctor_obj_iso hB Y n
  obtain ⟨eX⟩ := Q.nilradicalCohomologyFunctor_obj_iso hB X n
  have hi' := (Q.nilradicalComplexFunctor_shortExact hB Si hSi).homology_exact₂ n
  have hp' := (Q.nilradicalComplexFunctor_shortExact hB Sp hSp).homology_exact₂ n
  have hsub' : Representations.IsSubquotient L ((H n).obj Y) := by
    obtain ⟨N, a, b, ha, hb⟩ := hsub
    exact ⟨N, a ≫ eY.hom, b, (injective_of_mono eY.hom).comp ha, hb⟩
  obtain ⟨N, a, b, ha, hb⟩ := hsub'.transfer_of_compactMultiplicity hred
    ((H n).map i) ((H n).map p) ((H n).map (kernelInclusion p)) ((H n).map (cokernelProjection i))
    ((shortComplex_exact_iff_range _).mp hi') ((shortComplex_exact_iff_range _).mp hp')
    hk hc hL hT
  exact ⟨N, a ≫ eX.inv, b, (injective_of_mono eX.inv).comp ha, hb⟩

end ClassicalFPP.ProperThetaStableParabolic
