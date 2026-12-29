import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicNilradicalCounit
import ClassicalFPP.ParabolicCompactHermitian
import ClassicalFPP.RationalDeterminantTensor
import ClassicalFPP.OppositeInducedNilradicalResolution
import ClassicalFPP.TopCochainProjection
import ClassicalFPP.TopNilradicalCohomology
import ClassicalFPP.OppositeInducedRadicalCohomology

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)

local notation "d" => Module.finrank ℂ Q.u
local notation "W" => Q.radicalLeviModule hB
local notation "T" => exteriorPowerModule hB W d
local notation "i" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation "j" => LieSubalgebra.inclusion Q.levi_le_parabolic
local notation "X" => Q.normalizedParabolic Z
local notation "Y" => (restrictLieFunctor (j) Q.parabolicLevi_inclusion Q.parabolicLevi_adjoint).obj X
local notation "J" => Q.parabolicNilradicalComplex hB X
local notation:max "E" n:arg => Q.parabolicNilradicalEval hB X n

private local instance topExteriorFinite : FiniteDimensional ℂ (T).V :=
  Module.Finite.of_basis ((Module.finBasis ℂ Q.u).exteriorPower d)

private theorem normalizedParabolic_radical_action (x : Q.u) :
    (X).action ((i) x) = 0 := by
  change (Q.normalizedLevi Z).action (Q.projection ((i) x)) = 0
  rw [(Q.projection_kernel ((i) x)).mpr x.property, map_zero]

private theorem normalizedParabolic_top_coboundary (n : ℕ) (hn : d = n + 1) :
    (J).d n = 0 := by
  apply LinearMap.ext
  intro z
  apply (E (n + 1)).injective
  change E (n + 1) ((J).d n z) = E (n + 1) 0
  rw [Q.parabolicNilradicalEval_d, (E (n + 1)).map_zero]
  let ρ := ((X).action.comp (i)).toLinearMap
  let b := (LieAlgebra.ad ℂ Q.u).toLinearMap
  have hρ (x : Q.u) (v : (X).V) : (LinearMap.id : (X).V →ₗ[ℂ] (X).V) (ρ x v) = 0 := by
    change (X).action ((i) x) v = 0
    rw [Q.normalizedParabolic_radical_action Z, LinearMap.zero_apply]
  have he := topCochainPostcompose_differential_eq_zero ρ b
    (fun x y ↦ (lie_skew y x).symm) Q.positiveRadical_ad_trace_eq_zero n hn
    LinearMap.id hρ (E n z)
  apply AlternatingMap.ext
  intro v
  exact AlternatingMap.congr_fun he v

private theorem normalizedParabolic_top_cocycles : (J).d d = 0 := by
  apply LinearMap.ext
  intro z
  apply (E (d + 1)).injective
  change E (d + 1) ((J).d d z) = E (d + 1) 0
  rw [Q.parabolicNilradicalEval_d, (E (d + 1)).map_zero]
  apply AlternatingMap.ext
  intro v
  rw [AlternatingMap.zero_apply]
  apply AlternatingMap.map_linearDependent
  intro hv
  have h := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  omega

set_option maxHeartbeats 1700000 in
/-- Evaluation on a chosen volume element of the nilradical cancels
the determinant in the normalized coefficient, with the Levi action. -/
def normalizedParabolic_topTermIso (w : (T).V) (hw : w ≠ 0) :
    ((J).term d) ≅ Z := by
  have hdim : Module.finrank ℂ (T).V = 1 := by
    change Module.finrank ℂ (⋀[ℂ]^d Q.u) = 1
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  have hspan (v : (T).V) : ∃ a : ℂ, a • w = v :=
    (finrank_eq_one_iff_of_nonzero' w hw).mp hdim v
  let e₀ := tensorDualEval hB T Y
  let ev : ((J).term d).V →ₗ[ℂ] Z.V :=
    (LinearMap.applyₗ (R := ℂ) (M₂ := Z.V) w).comp e₀.toLinearMap
  let φ := Classical.choose (Module.Projective.exists_dual_eq_one ℂ hw)
  have hφ : φ w = 1 := Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ hw)
  let e := LinearEquiv.ofBijective ev ⟨fun x y hxy ↦ e₀.injective (LinearMap.ext fun v ↦ by
    obtain ⟨a, rfl⟩ := hspan v
    rw [map_smul, map_smul]
    exact congrArg (fun q : Z.V ↦ a • q) hxy), fun z ↦
      ⟨e₀.symm (φ.smulRight z), by
        change e₀ (e₀.symm (φ.smulRight z)) w = z
        rw [e₀.apply_symm_apply]
        change φ w • z = z
        rw [hφ, one_smul]⟩⟩
  refine isoOfLinearEquiv e ⟨fun x v ↦ ?_, ?_⟩
  · change e₀ (((J).term d).action x v) w = Z.action x (e₀ v w)
    refine (tensorDualEval_action hB T Y x v w).trans ?_
    change (Y).action x (e₀ v w) - e₀ v ((T).action x w) = Z.action x (e₀ v w)
    have hdet : (T).action x w = Q.determinantTrace x • w := by
      change exteriorAction ((W).action x) d w = _
      let a : Module.End ℂ Q.u := (W).action x
      exact topExteriorAction_eq_trace a (w : ⋀[ℂ]^d Q.u)
    rw [hdet, map_smul]
    have hAct (z : Z.V) : (Y).action x z = Z.action x z + Q.determinantTrace x • z := by
      change Q.leviDeterminantTwist Z.action (Q.projection ((j) x)) z = _
      rw [Q.projection_levis]
      exact Q.leviDeterminantTwist_apply Z.action x z
    let z : Z.V := e₀ v w
    exact (congrArg (fun y : Z.V ↦ y - Q.determinantTrace x • z) (hAct z)).trans
      (add_sub_cancel_right _ _)
  · symm
    letI := ((J).term d).coaction
    letI := Z.coaction
    apply colinear_of_algebraicPoints hB e.toLinearMap
    intro p v
    let q := toConv p
    have hdet (z : (T).V) : atPoint p (T).coaction z = p Q.determinantCharacter • z := by
      rw [exteriorPowerModule_coaction, radicalLeviModule_coaction]
      exact (topExterior_atPoint_of_finrank_eq Q.radicalCoaction d rfl p z).trans
        (congrArg (fun c : ℂ ↦ c • z) (det_atPoint p Q.radicalCoaction))
    have hc : p Q.determinantCharacter • atPoint (q⁻¹).ofConv (T).coaction w = w := by
      calc
        _ = atPoint q.ofConv (T).coaction (atPoint (q⁻¹).ofConv (T).coaction w) := (hdet _).symm
        _ = atPoint (q * q⁻¹).ofConv (T).coaction w := (atPoint_convMul (T).coaction q q⁻¹ w).symm
        _ = w := by rw [mul_inv_cancel, atPoint_convOne]
    change e₀ (atPoint q.ofConv ((J).term d).coaction v) w = atPoint p Z.coaction (e₀ v w)
    refine (tensorDualEval_atPoint hB T Y q v w).trans ?_
    let y := atPoint (q⁻¹).ofConv (T).coaction w
    let b := atPoint p Z.coaction
    let l : (T).V →ₗ[ℂ] Z.V := e₀ v
    let c := p Q.determinantCharacter
    change atPoint p (Y).coaction (l y) = b (l w)
    have hY : (Y).coaction = (X).coaction :=
      inflate_coaction (j) Q.parabolicLevi_inclusion Q.parabolicLevi_adjoint X
    have hX : (X).coaction = (Q.normalizedLevi Z).coaction :=
      inflate_coaction Q.projection Q.parabolic_projection_inclusion Q.projection_rational
        (Q.normalizedLevi Z)
    rw [hY, hX]
    refine (Q.normalizedLevi_atPoint_action Z p (l y)).trans ?_
    change c • b (l y) = b (l w)
    rw [← b.map_smul c (l y), ← l.map_smul c y]
    exact congrArg (fun t : (T).V ↦ b (l t)) hc

/-- The top cohomology isomorphism evaluates the actual alternating
cochain on the chosen volume vector. The identity specifies the map
on every cohomology class represented by a cycle. -/
theorem normalizedParabolic_topCohomology_volume
    (w : (T).V) (hw : w ≠ 0) :
    let K := (Q.parabolicNilradicalComplexFunctor hB).obj X
    ∃ e : K.homology d ≅ Z,
      K.homologyπ d ≫ e.hom =
        K.iCycles d ≫ (Q.normalizedParabolic_topTermIso hB Z w hw).hom := by
  let K := (Q.parabolicNilradicalComplexFunctor hB).obj X
  have hf : (K.sc d).f = 0 := by
    change K.d ((ComplexShape.up ℕ).prev d) d = 0
    cases hn' : d with
    | zero =>
      have hprev : (ComplexShape.up ℕ).prev 0 = 0 := by
        apply (ComplexShape.up ℕ).prev_eq_self'
        intro n hn
        change n + 1 = 0 at hn
        omega
      rw [hprev]
      exact K.shape 0 0 (by decide)
    | succ n =>
      have hz := Q.normalizedParabolic_top_coboundary hB Z n hn'
      rw [(ComplexShape.up ℕ).prev_eq' (show n + 1 = n + 1 from rfl)]
      change (J).toCategorical.d n (n + 1) = 0
      rw [Cochain.toCategorical_d]
      exact hom_ext hz
  have hg : (K.sc d).g = 0 := by
    change K.d d ((ComplexShape.up ℕ).next d) = 0
    rw [(ComplexShape.up ℕ).next_eq' (show d + 1 = d + 1 from rfl)]
    change (J).toCategorical.d d (d + 1) = 0
    rw [Cochain.toCategorical_d]
    exact hom_ext (Q.normalizedParabolic_top_cocycles hB Z)
  let H := ShortComplex.LeftHomologyData.ofZeros (K.sc d) hf hg
  let e := H.homologyIso
  let u := Q.normalizedParabolic_topTermIso hB Z w hw
  refine ⟨e ≪≫ u, ?_⟩
  change (K.sc d).homologyπ ≫ e.hom ≫ u.hom =
    (K.sc d).iCycles ≫ u.hom
  have hι := H.cyclesIso_hom_comp_i
  change H.cyclesIso.hom ≫ 𝟙 _ = (K.sc d).iCycles at hι
  exact (Category.assoc (K.sc d).homologyπ e.hom u.hom).symm.trans
    (congrArg (fun k ↦ k ≫ u.hom) (H.homologyπ_comp_homologyIso_hom.trans hι))

/-- The top nilradical cohomology of the normalized parabolic
coefficient recovers the inducing Levi module. -/
theorem normalizedParabolic_topCohomologyIso :
    Nonempty (Z ≅ ((Q.parabolicNilradicalComplexFunctor hB).obj X).homology d) := by
  have hdim : Module.finrank ℂ (T).V = 1 := by
    change Module.finrank ℂ (⋀[ℂ]^d Q.u) = 1
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (T).V by rw [hdim]; exact zero_lt_one)
  obtain ⟨e, _⟩ := Q.normalizedParabolic_topCohomology_volume hB Z w hw
  exact ⟨e.symm⟩

local notation "N" => P.k.comap Q.u.incl
local notation "Vq" => Q.u ⧸ (N).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "S" => Q.degree
local notation "Vdet" => (⋀[ℂ]^R Vq)

set_option maxHeartbeats 650000 in
/-- In the full top degree, every nonzero vector of the normalized
parabolic cochain term represents a nonzero cohomology class. -/
theorem normalizedParabolic_top_nonzero_class :
    let K := (Q.parabolicNilradicalComplexFunctor hB).obj X
    ∀ (z : (K.X (S + R)).V), z ≠ 0 →
      ∃ x : (K.cycles (S + R)).V,
        linearMap (K.iCycles (S + R)) x = z ∧ linearMap (K.homologyπ (S + R)) x ≠ 0 := by
  let K := (Q.parabolicNilradicalComplexFunctor hB).obj X
  have hm : S + R = d := by
    have h := (N).toSubmodule.finrank_quotient_add_finrank
    change Module.finrank ℂ Vq + Module.finrank ℂ N = d at h
    rw [Q.transverseRadical_finrank, Q.compactRadical_finrank_eq_degree, add_comm] at h
    exact h
  change ∀ (z : (K.X (S + R)).V), z ≠ 0 → _
  rw [hm]
  intro z hz
  have hzero : K.d d (d + 1) = 0 := by
    change (J).toCategorical.d d (d + 1) = 0
    rw [Cochain.toCategorical_d]
    exact hom_ext (Q.normalizedParabolic_top_cocycles hB Z)
  have hi : Function.Surjective (linearMap (K.iCycles d)) := by
    apply LinearMap.range_eq_top.mp
    let D := ShortComplex.mk (K.iCycles d) (K.d d (d + 1)) (K.iCycles_d _ _)
    have hD : D.Exact := ShortComplex.exact_of_f_is_kernel _
      (K.cyclesIsKernel d («j» := d + 1) ((ComplexShape.up ℕ).next_eq' rfl))
    rw [(shortComplex_exact_iff_range D).mp hD]
    change LinearMap.ker (linearMap (K.d d (d + 1))) = ⊤
    rw [hzero, linearMap_zero, LinearMap.ker_zero]
  obtain ⟨x, hx⟩ := hi z
  have hdim : Module.finrank ℂ (T).V = 1 := by
    change Module.finrank ℂ (⋀[ℂ]^d Q.u) = 1
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hdim]; decide :
    0 < Module.finrank ℂ (T).V)
  obtain ⟨e, he⟩ := Q.normalizedParabolic_topCohomology_volume hB Z w hw
  refine ⟨x, hx, ?_⟩
  intro h
  have hp := LinearMap.congr_fun (congrArg linearMap he) x
  change linearMap e.hom (linearMap (K.homologyπ d) x) =
    linearMap (Q.normalizedParabolic_topTermIso hB Z w hw).hom
      (linearMap (K.iCycles d) x) at hp
  rw [h, map_zero, hx] at hp
  exact hz ((injective_of_mono (Q.normalizedParabolic_topTermIso hB Z w hw).hom)
    (hp.symm.trans (map_zero _).symm))

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero compact top form with values in the normalized
coefficient gives a nonzero full top class after adjoining a
transverse form. The restriction against the chosen transverse
volume gives back the given compact form. -/
theorem normalizedParabolic_topCohomology_mixedLift
    (f : Cochain N Z.V S) (hf : f ≠ 0) (v : Vdet) (hv : v ≠ 0) :
    let K := (Q.parabolicNilradicalComplexFunctor hB).obj X
    ∃ z : (K.cycles (S + R)).V, linearMap (K.homologyπ (S + R)) z ≠ 0 ∧
      ∀ u : Fin S → N,
        mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection S R
          (E (S + R) (linearMap (K.iCycles (S + R)) z)) u v = f u := by
  let K := (Q.parabolicNilradicalComplexFunctor hB).obj X
  letI : FiniteDimensional ℂ Vdet :=
    Module.Finite.of_basis ((Module.finBasis ℂ Vq).exteriorPower R)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let j₀ : Z.V →ₗ[ℂ] (Vdet →ₗ[ℂ] Z.V) :=
    { toFun := φ.smulRight
      map_add' := fun x y ↦ LinearMap.ext fun t ↦ smul_add (φ t) x y
      map_smul' := fun a x ↦ LinearMap.ext fun t ↦ smul_comm (φ t) a x }
  let g : Cochain N (Vdet →ₗ[ℂ] Z.V) S := j₀.compAlternatingMap f
  have hg (u : Fin S → N) : g u v = f u := by
    change φ v • f u = f u
    rw [hφ, one_smul]
  obtain ⟨c, hc⟩ := (transverseCochainGradeRestriction_bijective (V := Z.V)
    (N).toSubmodule Q.transverseRadicalSection Q.transverseRadicalSection_mkQ S R).2 g
  obtain ⟨c₀, rfl⟩ := Submodule.mkQ_surjective _ c
  let x := (E (S + R)).symm c₀.val
  have hx : E (S + R) x = c₀.val := (E (S + R)).apply_symm_apply _
  have hcompact (u : Fin S → N) :
      mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection S R
        (E (S + R) x) u v = f u := by
    rw [hx]
    exact (congrArg (fun a : Cochain N (Vdet →ₗ[ℂ] Z.V) S ↦ a u v) hc).trans (hg u)
  have hx₀ : x ≠ 0 := by
    intro h
    apply hf
    apply AlternatingMap.ext
    intro u
    have hu := (hcompact u).symm
    simp only [h, map_zero, AlternatingMap.zero_apply, LinearMap.zero_apply] at hu
    change f u = (0 : Z.V) at hu
    exact hu
  obtain ⟨z, hz, hz₀⟩ := Q.normalizedParabolic_top_nonzero_class hB Z x hx₀
  exact ⟨z, hz₀, fun u ↦ by rw [hz]; exact hcompact u⟩

/-- The comparison from the prescribed inducing module to top
total cohomology, through the augmented coefficient. -/
def normalizedParabolicTopCohomologyIntoTotal
    (I : CategoryTheory.InjectiveResolution X) :
    Z ⟶ (Q.parabolicNilradicalTargetTotal hB I.cocomplex).homology d :=
  (Classical.choice (Q.normalizedParabolic_topCohomologyIso hB Z)).hom ≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) d).map
      (Q.parabolicNilradicalResolutionAugmentation hB I)

/-- The top total cohomology of the parabolic resolving terms
recovers the inducing module. The forward map uses the top exterior
cancellation and then the column-zero augmentation. -/
def normalizedParabolicTopTotalCohomologyIso
    (I : CategoryTheory.InjectiveResolution X) :
    Z ≅ (Q.parabolicNilradicalTargetTotal hB I.cocomplex).homology d := by
  let a := Q.parabolicNilradicalResolutionAugmentation hB I
  letI : QuasiIso a := Q.parabolicNilradicalResolutionAugmentation_quasiIso hB I
  exact Classical.choice (Q.normalizedParabolic_topCohomologyIso hB Z) ≪≫
    asIso (HomologicalComplex.homologyMap a d)

/-- The induced morphism of top total cohomology, obtained from the
actual coinduction counit. -/
def normalizedRightInductionTotalCohomologyCounit
    (I : CategoryTheory.InjectiveResolution X) :
    (Q.parabolicNilradicalSourceTotal hB I.cocomplex).homology d ⟶
      (Q.parabolicNilradicalTargetTotal hB I.cocomplex).homology d :=
  (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) d).map
    (Q.parabolicNilradicalTotalCounit hB I.cocomplex)

/-- The counit from the top total cohomology of the resolving
complex for right induction to the original inducing Levi pair. -/
def normalizedRightInductionTotalCounit
    (I : CategoryTheory.InjectiveResolution X) :
    (Q.parabolicNilradicalSourceTotal hB I.cocomplex).homology d ⟶ Z :=
  Q.normalizedRightInductionTotalCohomologyCounit hB Z I ≫
    (Q.normalizedParabolicTopTotalCohomologyIso hB Z I).inv

/-- The resolving rows used for the total counit compute the actual
right cohomological induction in every degree. -/
def rightInductionIso_resolvingCohomology
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    (I : CategoryTheory.InjectiveResolution X) (n : ℕ) :
    Q.rightCohomologicalInduction n Z ≅
      ((Q.parabolicZuckermanCoinduction.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).homology n := by
  letI := enoughInjectives Q.parabolic_preservesBracket
  letI : (Q.parabolicZuckermanCoinduction).Additive :=
    Q.parabolicZuckermanCoinductionAdjunction.right_adjoint_additive
  exact Q.rightCohomologicalInductionIso_parabolicRightDerived hB l hl h₁ n Z ≪≫
    I.isoRightDerivedObj Q.parabolicZuckermanCoinduction n

end ClassicalFPP.ProperThetaStableParabolic
