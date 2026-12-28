import ClassicalFPP.RightInductionResolvingCounitRestriction
import ClassicalFPP.ResolvingTotalDiagonal

noncomputable section

set_option maxHeartbeats 1050000

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["resolvingHomToParabolicTotal_projective_nonzeroClass",
    "resolvingHomToParabolicTotal_homotopy",
    "resolvingHomToParabolicTotal_injective_nonzeroClass"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits WithConv CochainComplex.HomComplex LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.LieCochain
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.BottomLayerCartan

universe u

open ClassicalFPP.ResolvingDiagonal

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "tangentLie" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hTangentAdj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "N" => P.k.comap Q.u.incl
local notation "r" => Q.compactRadicalCompactIncl
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "Coind" => Q.lieCoinductionFunctor
local notation:max "X" W:arg => (Coind).obj W
local notation:max "Y" W:arg => (ResM).obj (X W)
set_option hygiene false in
local notation "PMod" => Representations.{u} Q.parabolicPair
local notation:max "T₀" T:arg => restrictCompact (Q.compactLiePairRestriction hC) T
local notation:max "G" T:arg => tensorRight (finiteDualModule hB (T₀ T)) hB
local notation:max "GW" T:arg W:arg => (G T).obj (Y W)
local notation:max "Rel" T:arg W:arg => relativePairCochains (tangentLie) (M) (L)
  (hP) (hTangentAdj) hB (hinc) (hder) (GW T W)
local notation:max "d" T:arg W:arg => relativePairCochainDifferential (tangentLie) (M) (L)
  (hP) (hTangentAdj) hB (hinc) (hder) (GW T W) (Q.compactLeviTangentPair_full hC hB)
set_option hygiene false in
local notation:max "ε" W:arg => RationalCoinduction.evaluation.{u, u, u} Q.q W Q.ambient_preservesBracket
local notation "i" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation:max "ρ" W:arg => ((W).action.comp ((i).comp (N).incl)).toLinearMap

attribute [local instance] ClassicalFPP.Representations.finiteDimensional_restrictCompact

variable (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]

local notation "hQ" => Q.compactLeviTangentPair_full hC hB
local notation "hred" => C.levi_isLinearlyReductive
local notation "R" => Q.noncompactRadicalDegree
local notation "Ldet" => ⋀[ℂ]^R (Q.u ⧸ (N).toSubmodule)
local notation "J" => C.compactTypeProjectiveResolution T
local notation:max "κ" W:arg => relativePairTensorCochainIso (tangentLie) (M) (L)
  (hP) (hTangentAdj) hB (hinc) (hder) (hQ) (hred) (T₀ T) (Y W)
local notation:max "Pᵥ" W:arg n:arg => Q.parabolicNilradicalEval hB W (n + R)

open scoped BigOperators

attribute [local instance] Representations.hasTotal_natCochain

variable (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l)
  (h₁ : l (1 : B) = 1) (Z : Representations.{u} Q.leviPair)
  (I : CategoryTheory.InjectiveResolution (Q.normalizedParabolic Z))

local notation "Ic" => Q.parabolicResolvingCompactResolution hC hB l hl h₁ Z I
local notation "s" => ComplexShape.up ℕ
local notation "K₂" => ((Q.parabolicNilradicalComplexFunctor hB).mapHomologicalComplex (s)).obj I.cocomplex
local notation:max "W" p:arg => I.cocomplex.X p
local notation:max "HomC" n:arg => CochainComplex.HomComplex.Cochain (J).cochainComplex (Ic).cochainComplex n
local notation:max "ev" v:arg φ:arg p:arg a:arg => C.resolvingRelativeHomToParabolicCochain T (W p) v φ a
local notation:max "Ediag" v:arg φ:arg => fun p a ↦ ev v φ p a
local notation "sgn" => resolvingExteriorSign

/-- The image on the total complex of a Hom cochain of the compact
projective and parabolic injective resolutions. -/
def resolvingHomToParabolicTotal (v : T.V) (φ : Module.Dual ℂ Ldet) (n : ℕ)
    (z : HomC n) : ((HomologicalComplex₂.total (K₂) (s)).X (n + R)).V :=
  ResolvingDiagonal.value (J) (Ic) (K₂) R (Ediag v φ) n z

theorem resolvingHomToParabolicTotal_sub (v : T.V) (φ : Module.Dual ℂ Ldet)
    (n : ℕ) (z w : HomC n) :
    C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n (z - w) =
      C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n z -
        C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n w := by
  exact ResolvingDiagonal.value_sub (J) (Ic) (K₂) R (Ediag v φ) n z w
/-- Evaluation and top transverse extension transport the Hom coboundary
to the actual differential of the parabolic total complex. -/
theorem resolvingHomToParabolicTotal_d (v : T.V) (hv : ∀ x : N, T.action (r x) v = 0)
    (φ : Module.Dual ℂ Ldet) (n : ℕ) (z : HomC n) :
    linearMap ((HomologicalComplex₂.total (K₂) (s)).d (n + R) (n + R + 1))
      (C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n z) =
    linearMap (eqToHom (congrArg (HomologicalComplex₂.total (K₂) (s)).X (Nat.add_right_comm n 1 R)))
      (C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ (n + 1) (δ n ((n + 1 : ℕ) : ℤ) z)) := by
  exact ResolvingDiagonal.value_d (J) (Ic) (K₂) R (Ediag v φ)
    (fun p a f ↦ C.resolvingRelativeHomToParabolicCochain_map T
      (I.cocomplex.d p (p + 1)) v φ a f)
    (fun p a f ↦ C.resolvingRelativeHomToParabolicCochain_d_cast T (W p) v hv φ a f)
    n z

variable (n : ℕ)
  (f : (C.compactTypeProjectiveResolution T).complex.X n ⟶
    (restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion C.ambientPoints)
      (Q.compactLieAtLeviGroup_adjoint C.ambientPoints)).obj
        (Q.lieCoinductionFunctor.obj (Q.normalizedParabolic Z)))
  (hf : (C.compactTypeProjectiveResolution T).complex.d (n + 1) n ≫ f = 0)
  (g : restrictCompact (Q.compactLiePairRestriction C.ambientPoints) T ⟶
    (Q.parabolicResolvingCompactResolution C.ambientPoints C.leviPoints l hl h₁ Z I).cocomplex.X n)
  (hg : g ≫ (Q.parabolicResolvingCompactResolution C.ambientPoints C.leviPoints l hl h₁ Z I).cocomplex.d
    n (n + 1) = 0)

local notation "uP" => (projectiveResolutionExtCocycle (J) n f hf).postcomp (Ic).ι'
local notation "uI" => (injectiveResolutionExtCocycle (Ic) n g hg).precomp (J).π'

/-- Only the zero resolving column contributes to the total image of the
augmented projective representative. -/
theorem resolvingHomToParabolicTotal_projective (v : T.V) (φ : Module.Dual ℂ Ldet) :
    C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n (uP).1 =
      linearMap (HomologicalComplex₂.ιTotal (K₂) (s) 0 (n + R) (n + R) (Nat.zero_add _))
        (sgn n • ev v φ 0 n (f ≫ (ResM).map ((Coind).map (I.ι.f 0)))) := by
  refine (ResolvingDiagonal.value_projective (J) (Ic) (K₂) R (Ediag v φ) n f hf).trans ?_
  rw [Q.parabolicResolvingCompactResolution_ι_zero]
  rfl

/-- Only the zero exterior degree contributes to the total image of the
augmented injective representative. -/
theorem resolvingHomToParabolicTotal_injective (v : T.V) (φ : Module.Dual ℂ Ldet) :
    C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n (uI).1 =
      linearMap (HomologicalComplex₂.ιTotal (K₂) (s) n (0 + R) (n + R) (congrArg (n + ·) (Nat.zero_add R)))
        (ev v φ n 0 ((J).π.f 0 ≫ g)) := by
  exact ResolvingDiagonal.value_injective (J) (Ic) (K₂) R (Ediag v φ) n g hg

/-- The augmented projective representative has nonzero total class
when its compact nilradical evaluation in top degree is nonzero. -/
theorem resolvingHomToParabolicTotal_projective_nonzeroClass
    (v : T.V) (φ : Module.Dual ℂ Ldet) (t : Ldet) (ht : φ t = 1)
    (hn : n = Q.degree)
    (hγ : C.normalizedRelativeCounitOnCompactRadical T Z v n
      ((κ (Q.normalizedParabolic Z)).hom.f n f) ≠ 0) :
    let A := HomologicalComplex₂.total (K₂) (s)
    ∃ x : (A.cycles (n + R)).V,
      linearMap (A.iCycles (n + R)) x =
        C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n (uP).1 ∧
      linearMap (A.homologyπ (n + R)) x ≠ 0 := by
  subst n
  let n := Q.degree
  let W₀ := Q.normalizedParabolic Z
  let E₀ := Q.parabolicNilradicalEval hB W₀ (n + R)
  let γ := C.normalizedRelativeCounitOnCompactRadical T Z v n ((κ W₀).hom.f n f)
  let x₀ := C.resolvingRelativeHomToParabolicCochain T W₀ v φ n f
  have hx₀ : x₀ ≠ 0 := by
    intro hx
    apply hγ
    have he : E₀ x₀ = Q.parabolicTopTransverseExtension n
        (Q.parabolicTopTransverseVolumeMap W₀ φ n γ) := by
      exact E₀.apply_symm_apply (Q.parabolicTopTransverseExtension n
        (Q.parabolicTopTransverseVolumeMap W₀ φ n γ))
    have hr := Q.parabolicTopTransverseExtension_restrict n
      (Q.parabolicTopTransverseVolumeMap W₀ φ n γ)
    have hz := he.symm.trans ((congrArg E₀ hx).trans E₀.map_zero)
    rw [hz, map_zero] at hr
    apply AlternatingMap.ext
    intro a
    have ha := congrArg (fun y : Cochain N (Ldet →ₗ[ℂ] W₀.V) n ↦ y a t) hr
    change 0 = φ t • γ a at ha
    rwa [ht, one_smul, eq_comm] at ha
  have hx₁ : sgn n • x₀ ≠ 0 := by
    intro h
    apply hx₀
    have he := congrArg (fun y ↦ (sgn n)⁻¹ • y) h
    simpa only [smul_smul, inv_mul_cancel, one_smul, smul_zero] using he
  have hclass₀ := Q.normalizedParabolic_top_nonzero_class hB Z _ hx₁
  obtain ⟨y, hy, hy₀⟩ := hclass₀
  let a := Q.parabolicNilradicalResolutionAugmentation hB I
  letI : QuasiIso a := Q.parabolicNilradicalResolutionAugmentation_quasiIso hB I
  let x := linearMap (HomologicalComplex.cyclesMap a (n + R)) y
  refine ⟨x, ?_, ?_⟩
  · have he := LinearMap.congr_fun
      (congrArg linearMap (HomologicalComplex.cyclesMap_i a (n + R))) y
    refine he.trans ((congrArg (linearMap (a.f (n + R))) hy).trans ?_)
    refine Eq.trans ?_ (C.resolvingHomToParabolicTotal_projective T l hl h₁ Z I n f hf v φ).symm
    let u := linearMap (((Q.parabolicNilradicalComplexFunctor hB).map (I.ι.f 0)).f (n + R))
    have hu := C.resolvingRelativeHomToParabolicCochain_map T (I.ι.f 0) v φ n f
    exact congrArg (linearMap (HomologicalComplex₂.ιTotal (K₂) (s) 0 (n + R) (n + R)
      (Nat.zero_add _))) ((linearMap_sign u (sgn n) x₀).trans
        (congrArg (fun z ↦ sgn n • z) hu))
  · exact ResolvingDiagonal.nonzeroClass_map a (n + R) y hy₀

private theorem shifted_coboundary_nat {C₁ : Type*} [Category C₁] [Preadditive C₁]
    {K₁ L₁ : CochainComplex C₁ ℤ} (n : ℕ)
    {f g : K₁ ⟶ L₁⟦((n+1 : ℕ) : ℤ)⟧} (H : Homotopy f g) :
    ∃ b : CochainComplex.HomComplex.Cochain K₁ L₁ n, δ n ((n+1 : ℕ) : ℤ) b =
      (Cocycle.equivHomShift f).1 - (Cocycle.equivHomShift g).1 := by
  have h := homotopy_homComplex_coboundary ((n+1 : ℕ) : ℤ) H
  rw [show ((n+1 : ℕ) : ℤ) - 1 = n by omega] at h
  exact h

set_option maxHeartbeats 2050000 in
/-- Homotopic augmented morphisms have total images whose difference
is the coboundary of the image of the homotopy. -/
theorem resolvingHomToParabolicTotal_homotopy (v : T.V) (hv : ∀ x : N, T.action (r x) v = 0)
    (φ : Module.Dual ℂ Ldet) (n : ℕ)
    {f g : (J).cochainComplex ⟶ (Ic).cochainComplex⟦((n + 1 : ℕ) : ℤ)⟧}
    (H : Homotopy f g) :
    ∃ w : ((HomologicalComplex₂.total (K₂) (s)).X (n + R)).V,
      linearMap ((HomologicalComplex₂.total (K₂) (s)).d (n + R) (n + R + 1)) w =
        linearMap (eqToHom (congrArg (HomologicalComplex₂.total (K₂) (s)).X (Nat.add_right_comm n 1 R)))
          (C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ (n + 1) (Cocycle.equivHomShift f).1 -
            C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ (n + 1) (Cocycle.equivHomShift g).1) := by
  obtain ⟨z, hz⟩ := shifted_coboundary_nat n H
  refine ⟨C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ n z, ?_⟩
  refine (C.resolvingHomToParabolicTotal_d T l hl h₁ Z I v hv φ n z).trans ?_
  exact congrArg (linearMap (eqToHom (congrArg (HomologicalComplex₂.total (K₂) (s)).X
    (Nat.add_right_comm n 1 R)))) ((congrArg
      (C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ (n+1)) hz).trans
      (C.resolvingHomToParabolicTotal_sub T l hl h₁ Z I v φ (n+1) _ _))

private theorem nonzeroTotalCycle_reindex {A : CochainComplex (Representations.{u} Q.leviPair) ℕ}
    {m m' : ℕ} (h : m = m') (x : (A.X m).V) :
    (∃ y : (A.cycles m).V, linearMap (A.iCycles m) y = x ∧
      linearMap (A.homologyπ m) y ≠ 0) ↔
    (∃ y' : (A.cycles m').V, linearMap (A.iCycles m') y' =
      linearMap (eqToHom (congrArg A.X h)) x ∧
      linearMap (A.homologyπ m') y' ≠ 0) := by
  subst m'
  simp [linearMap_id]

set_option maxHeartbeats 1900000 in
/-- A nonzero top relative evaluation gives a nonzero total class for
the homotopic injective counit representative. -/
theorem resolvingHomToParabolicTotal_injective_nonzeroClass
    (k : ℕ) (hk : k + 1 = Q.degree) (v : T.V)
    (hv : ∀ x : N, T.action (r x) v = 0)
    (φ : Module.Dual ℂ Ldet) (t : Ldet) (ht : φ t = 1)
    (f₀ : (J).complex.X (k + 1) ⟶ Y (Q.normalizedParabolic Z))
    (hf₀ : (J).complex.d (k + 2) (k + 1) ≫ f₀ = 0)
    (g₀ : T₀ T ⟶ (Ic).cocomplex.X (k + 1))
    (hg₀ : g₀ ≫ (Ic).cocomplex.d (k + 1) (k + 2) = 0)
    (hγ : C.normalizedRelativeCounitOnCompactRadical T Z v (k + 1)
      ((κ (Q.normalizedParabolic Z)).hom.f (k + 1) f₀) ≠ 0)
    (H : Homotopy
      ((Cocycle.equivHomShift.symm (projectiveResolutionExtCocycle (J) (k + 1) f₀ hf₀)) ≫
        (Ic).ι'⟦((k + 1 : ℕ) : ℤ)⟧')
      ((J).π' ≫ Cocycle.equivHomShift.symm (injectiveResolutionExtCocycle (Ic) (k + 1) g₀ hg₀))) :
    let A := HomologicalComplex₂.total (K₂) (s)
    ∃ x : (A.cycles (k + 1 + R)).V,
      linearMap (A.iCycles (k + 1 + R)) x =
        linearMap (HomologicalComplex₂.ιTotal (K₂) (s) (k + 1) (0 + R) (k + 1 + R)
          (congrArg (k + 1 + ·) (Nat.zero_add R)))
          (ev v φ (k + 1) 0 ((J).π.f 0 ≫ g₀)) ∧
      linearMap (A.homologyπ (k + 1 + R)) x ≠ 0 := by
  let A := HomologicalComplex₂.total (K₂) (s)
  let e : k + 1 + R = k + R + 1 := Nat.add_right_comm k 1 R
  let cg := (injectiveResolutionExtCocycle (Ic) (k + 1) g₀ hg₀).precomp (J).π'
  let cf := (projectiveResolutionExtCocycle (J) (k + 1) f₀ hf₀).postcomp (Ic).ι'
  let Φ := C.resolvingHomToParabolicTotal T l hl h₁ Z I v φ (k + 1)
  have hp := C.resolvingHomToParabolicTotal_projective_nonzeroClass T l hl h₁ Z I
    (k + 1) f₀ hf₀ v φ t ht hk hγ
  have hreindex₀ := (nonzeroTotalCycle_reindex (A := A) e (Φ cf.1)).mp hp
  obtain ⟨p₀, hp₀, hp₁⟩ := hreindex₀
  have HH : Homotopy (Cocycle.equivHomShift.symm cf) (Cocycle.equivHomShift.symm cg) := by
    have ep := Cocycle.equivHomShift_symm_postcomp
      (projectiveResolutionExtCocycle (J) (k + 1) f₀ hf₀) (Ic).ι'
    have ei := Cocycle.equivHomShift_symm_precomp
      (injectiveResolutionExtCocycle (Ic) (k + 1) g₀ hg₀) (J).π'
    exact Eq.mp (congrArg₂ Homotopy ep.symm ei.symm) H
  have hhomot₀ := C.resolvingHomToParabolicTotal_homotopy T l hl h₁ Z I v hv φ k HH
  obtain ⟨b, hb⟩ := hhomot₀
  simp only [AddEquiv.apply_symm_apply] at hb
  have hs := (map_sub (linearMap (eqToHom (congrArg A.X e))) (Φ cf.1) (Φ cg.1))
  have hdiff := hb.trans hs
  rw [← hp₀] at hdiff
  have hsub₀ := Representations.exists_total_cycle_of_sub_boundary (K₂) p₀ _ b hdiff.symm
  obtain ⟨x, hx₀, hx₁⟩ := hsub₀
  have hw : ∃ y : (A.cycles (k + 1 + R)).V,
      linearMap (A.iCycles (k + 1 + R)) y = Φ cg.1 ∧
      linearMap (A.homologyπ (k + 1 + R)) y ≠ 0 :=
    (nonzeroTotalCycle_reindex (A := A) e (Φ cg.1)).mpr
      ⟨x, hx₀, fun h ↦ hp₁ (hx₁.symm.trans h)⟩
  rw [show Φ cg.1 = _ from
    C.resolvingHomToParabolicTotal_injective T l hl h₁ Z I (k + 1) g₀ hg₀ v φ] at hw
  exact hw

end ClassicalFPP.BottomLayerCartan
